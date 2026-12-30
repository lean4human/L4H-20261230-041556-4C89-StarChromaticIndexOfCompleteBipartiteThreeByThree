import Mathlib.Data.Fintype.Card

def starLink {V E : Type} (a b : E → V) (e : E) (u v : V) : Prop :=
  (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u)

def starMeet {V E : Type} (a b : E → V) (e f : E) : Prop :=
  e ≠ f ∧ (a e = a f ∨ a e = b f ∨ b e = a f ∨ b e = b f)

def starEdge {V E : Type} (a b : E → V) {q : ℕ} (c : E → Fin q) : Prop :=
  (∀ e f, starMeet a b e f → c e ≠ c f) ∧
  (∀ (v : Fin 5 → V) (e : Fin 4 → E), Function.Injective v →
    (∀ i, starLink a b (e i) (v i.castSucc) (v i.succ)) →
    ¬ (c (e 0) = c (e 2) ∧ c (e 1) = c (e 3))) ∧
  (∀ (v : Fin 4 → V) (e : Fin 4 → E), Function.Injective v →
    (∀ i, starLink a b (e i) (v i) (v (i + 1))) →
    ¬ (c (e 0) = c (e 2) ∧ c (e 1) = c (e 3)))

def colorableBipartiteThree (q : ℕ) : Prop :=
  ∃ c : (Fin 3 × Fin 3) → Fin q,
    starEdge (fun e => (false, e.1)) (fun e => (true, e.2)) c

def wishpool_target_prop : Prop :=
  colorableBipartiteThree 6 ∧ ¬ colorableBipartiteThree 5
