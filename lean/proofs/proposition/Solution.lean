import Mathlib
import Target

theorem Star.link {e : Fin 3 × Fin 3} {u w : Bool × Fin 3}
    (h : starLink (fun e : Fin 3 × Fin 3 => (false, e.1)) (fun e : Fin 3 × Fin 3 => (true, e.2)) e u w) :
    (u = (false, e.1) ∧ w = (true, e.2)) ∨ (u = (true, e.2) ∧ w = (false, e.1)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

theorem Star.ne1 {s : Bool} {x y : Fin 3} {u w : Bool × Fin 3}
    (d : u ≠ w) (hu : u = (s, x)) (hw : w = (s, y)) : x ≠ y :=
  fun h => d (by rw [hu, hw, h])

theorem Star.proper_of {q : ℕ} (c : Fin 3 × Fin 3 → Fin q)
    (hrow : ∀ a b b', b ≠ b' → c (a, b) ≠ c (a, b'))
    (hcol : ∀ a a' b, a ≠ a' → c (a, b) ≠ c (a', b)) :
    ∀ e f, starMeet (fun e : Fin 3 × Fin 3 => (false, e.1)) (fun e : Fin 3 × Fin 3 => (true, e.2)) e f → c e ≠ c f := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨hne, h⟩
  simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false, false_and, false_or] at h
  rcases h with h | h
  · subst h
    exact hrow a b b' (fun hb => hne (by rw [hb]))
  · subst h
    exact hcol a a' b (fun ha => hne (by rw [ha]))

theorem Star.path_of {q : ℕ} (c : Fin 3 × Fin 3 → Fin q)
    (hp1 : ∀ a0 a1 a2 b0 b1, a0 ≠ a1 → a0 ≠ a2 → a1 ≠ a2 → b0 ≠ b1 →
      ¬(c (a0, b0) = c (a1, b1) ∧ c (a1, b0) = c (a2, b1)))
    (hp2 : ∀ a0 a1 b0 b1 b2, a0 ≠ a1 → b0 ≠ b1 → b0 ≠ b2 → b1 ≠ b2 →
      ¬(c (a0, b0) = c (a1, b1) ∧ c (a0, b1) = c (a1, b2)))
    (v : Fin 5 → Bool × Fin 3) (e : Fin 4 → Fin 3 × Fin 3) (hinj : Function.Injective v)
    (hl : ∀ i, starLink (fun e : Fin 3 × Fin 3 => (false, e.1)) (fun e : Fin 3 × Fin 3 => (true, e.2)) (e i) (v i.castSucc) (v i.succ)) :
    ¬(c (e 0) = c (e 2) ∧ c (e 1) = c (e 3)) := by
  have h0 : (v 0 = (false, (e 0).1) ∧ v 1 = (true, (e 0).2)) ∨ (v 0 = (true, (e 0).2) ∧ v 1 = (false, (e 0).1)) := Star.link (hl 0)
  have h1 : (v 1 = (false, (e 1).1) ∧ v 2 = (true, (e 1).2)) ∨ (v 1 = (true, (e 1).2) ∧ v 2 = (false, (e 1).1)) := Star.link (hl 1)
  have h2 : (v 2 = (false, (e 2).1) ∧ v 3 = (true, (e 2).2)) ∨ (v 2 = (true, (e 2).2) ∧ v 3 = (false, (e 2).1)) := Star.link (hl 2)
  have h3 : (v 3 = (false, (e 3).1) ∧ v 4 = (true, (e 3).2)) ∨ (v 3 = (true, (e 3).2) ∧ v 4 = (false, (e 3).1)) := Star.link (hl 3)
  have d02 : v 0 ≠ v 2 := fun h => absurd (hinj h) (by decide)
  have d04 : v 0 ≠ v 4 := fun h => absurd (hinj h) (by decide)
  have d24 : v 2 ≠ v 4 := fun h => absurd (hinj h) (by decide)
  have d13 : v 1 ≠ v 3 := fun h => absurd (hinj h) (by decide)
  rcases h0 with ⟨p0, q0⟩ | ⟨p0, q0⟩
  · rcases h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩
    · exact absurd (q0.symm.trans p1) (by simp)
    · rcases h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩
      · rcases h3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
        · exact absurd (q2.symm.trans p3) (by simp)
        · have k01 := (Prod.mk.inj (q0.symm.trans p1)).2
          have k12 := (Prod.mk.inj (q1.symm.trans p2)).2
          have k23 := (Prod.mk.inj (q2.symm.trans p3)).2
          have E1 : e 1 = ((e 1).1, (e 0).2) := Prod.ext rfl k01.symm
          have E2 : e 2 = ((e 1).1, (e 2).2) := Prod.ext k12.symm rfl
          have E3 : e 3 = ((e 3).1, (e 2).2) := Prod.ext rfl k23.symm
          rintro ⟨g1, g2⟩
          exact hp1 (e 0).1 (e 1).1 (e 3).1 (e 0).2 (e 2).2 (Star.ne1 d02 p0 q1) (Star.ne1 d04 p0 q3) (Star.ne1 d24 q1 q3) (Star.ne1 d13 q0 q2)
            ⟨g1.trans (congrArg c E2), (congrArg c E1).symm.trans (g2.trans (congrArg c E3))⟩
      · exact absurd (q1.symm.trans p2) (by simp)
  · rcases h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩
    · rcases h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩
      · exact absurd (q1.symm.trans p2) (by simp)
      · rcases h3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
        · have k01 := (Prod.mk.inj (q0.symm.trans p1)).2
          have k12 := (Prod.mk.inj (q1.symm.trans p2)).2
          have k23 := (Prod.mk.inj (q2.symm.trans p3)).2
          have E1 : e 1 = ((e 0).1, (e 1).2) := Prod.ext k01.symm rfl
          have E2 : e 2 = ((e 2).1, (e 1).2) := Prod.ext rfl k12.symm
          have E3 : e 3 = ((e 2).1, (e 3).2) := Prod.ext k23.symm rfl
          rintro ⟨g1, g2⟩
          exact hp2 (e 0).1 (e 2).1 (e 0).2 (e 1).2 (e 3).2 (Star.ne1 d13 q0 q2) (Star.ne1 d02 p0 q1) (Star.ne1 d04 p0 q3) (Star.ne1 d24 q1 q3)
            ⟨g1.trans (congrArg c E2), (congrArg c E1).symm.trans (g2.trans (congrArg c E3))⟩
        · exact absurd (q2.symm.trans p3) (by simp)
    · exact absurd (q0.symm.trans p1) (by simp)

theorem Star.cycle_of {q : ℕ} (c : Fin 3 × Fin 3 → Fin q)
    (hc : ∀ a0 a1 b0 b1, a0 ≠ a1 → b0 ≠ b1 →
      ¬(c (a0, b0) = c (a1, b1) ∧ c (a1, b0) = c (a0, b1)))
    (v : Fin 4 → Bool × Fin 3) (e : Fin 4 → Fin 3 × Fin 3) (hinj : Function.Injective v)
    (hl : ∀ i, starLink (fun e : Fin 3 × Fin 3 => (false, e.1)) (fun e : Fin 3 × Fin 3 => (true, e.2)) (e i) (v i) (v (i + 1))) :
    ¬(c (e 0) = c (e 2) ∧ c (e 1) = c (e 3)) := by
  have h0 : (v 0 = (false, (e 0).1) ∧ v 1 = (true, (e 0).2)) ∨ (v 0 = (true, (e 0).2) ∧ v 1 = (false, (e 0).1)) := Star.link (hl 0)
  have h1 : (v 1 = (false, (e 1).1) ∧ v 2 = (true, (e 1).2)) ∨ (v 1 = (true, (e 1).2) ∧ v 2 = (false, (e 1).1)) := Star.link (hl 1)
  have h2 : (v 2 = (false, (e 2).1) ∧ v 3 = (true, (e 2).2)) ∨ (v 2 = (true, (e 2).2) ∧ v 3 = (false, (e 2).1)) := Star.link (hl 2)
  have h3 : (v 3 = (false, (e 3).1) ∧ v 0 = (true, (e 3).2)) ∨ (v 3 = (true, (e 3).2) ∧ v 0 = (false, (e 3).1)) := Star.link (hl 3)
  have d02 : v 0 ≠ v 2 := fun h => absurd (hinj h) (by decide)
  have d13 : v 1 ≠ v 3 := fun h => absurd (hinj h) (by decide)
  rcases h0 with ⟨p0, q0⟩ | ⟨p0, q0⟩
  · rcases h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩
    · exact absurd (q0.symm.trans p1) (by simp)
    · rcases h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩
      · rcases h3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
        · exact absurd (q2.symm.trans p3) (by simp)
        · have k01 := (Prod.mk.inj (q0.symm.trans p1)).2
          have k12 := (Prod.mk.inj (q1.symm.trans p2)).2
          have k23 := (Prod.mk.inj (q2.symm.trans p3)).2
          have k30 := (Prod.mk.inj (q3.symm.trans p0)).2
          have E1 : e 1 = ((e 1).1, (e 0).2) := Prod.ext rfl k01.symm
          have E2 : e 2 = ((e 1).1, (e 2).2) := Prod.ext k12.symm rfl
          have E3 : e 3 = ((e 0).1, (e 2).2) := Prod.ext k30 k23.symm
          rintro ⟨g1, g2⟩
          exact hc (e 0).1 (e 1).1 (e 0).2 (e 2).2 (Star.ne1 d02 p0 q1) (Star.ne1 d13 q0 q2)
            ⟨g1.trans (congrArg c E2), (congrArg c E1).symm.trans (g2.trans (congrArg c E3))⟩
      · exact absurd (q1.symm.trans p2) (by simp)
  · rcases h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩
    · rcases h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩
      · exact absurd (q1.symm.trans p2) (by simp)
      · rcases h3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
        · have k01 := (Prod.mk.inj (q0.symm.trans p1)).2
          have k12 := (Prod.mk.inj (q1.symm.trans p2)).2
          have k23 := (Prod.mk.inj (q2.symm.trans p3)).2
          have k30 := (Prod.mk.inj (q3.symm.trans p0)).2
          have E1 : e 1 = ((e 0).1, (e 1).2) := Prod.ext k01.symm rfl
          have E2 : e 2 = ((e 2).1, (e 1).2) := Prod.ext rfl k12.symm
          have E3 : e 3 = ((e 2).1, (e 0).2) := Prod.ext k23.symm k30
          rintro ⟨g1, g2⟩
          exact hc (e 0).1 (e 2).1 (e 0).2 (e 1).2 (Star.ne1 d13 q0 q2) (Star.ne1 d02 p0 q1)
            ⟨g1.trans (congrArg c E2), (congrArg c E3).symm.trans (g2.symm.trans (congrArg c E1))⟩
        · exact absurd (q2.symm.trans p3) (by simp)
    · exact absurd (q0.symm.trans p1) (by simp)

theorem Star.edge_of {q : ℕ} (c : Fin 3 × Fin 3 → Fin q)
    (hrow : ∀ a b b', b ≠ b' → c (a, b) ≠ c (a, b'))
    (hcol : ∀ a a' b, a ≠ a' → c (a, b) ≠ c (a', b))
    (hp1 : ∀ a0 a1 a2 b0 b1, a0 ≠ a1 → a0 ≠ a2 → a1 ≠ a2 → b0 ≠ b1 →
      ¬(c (a0, b0) = c (a1, b1) ∧ c (a1, b0) = c (a2, b1)))
    (hp2 : ∀ a0 a1 b0 b1 b2, a0 ≠ a1 → b0 ≠ b1 → b0 ≠ b2 → b1 ≠ b2 →
      ¬(c (a0, b0) = c (a1, b1) ∧ c (a0, b1) = c (a1, b2)))
    (hc : ∀ a0 a1 b0 b1, a0 ≠ a1 → b0 ≠ b1 →
      ¬(c (a0, b0) = c (a1, b1) ∧ c (a1, b0) = c (a0, b1))) :
    starEdge (fun e : Fin 3 × Fin 3 => (false, e.1)) (fun e : Fin 3 × Fin 3 => (true, e.2)) c :=
  ⟨Star.proper_of c hrow hcol, Star.path_of c hp1 hp2, Star.cycle_of c hc⟩

theorem Star.row_of {q : ℕ} (c : Fin 3 × Fin 3 → Fin q) (h : starEdge (fun e : Fin 3 × Fin 3 => (false, e.1)) (fun e : Fin 3 × Fin 3 => (true, e.2)) c) :
    ∀ a b b', b ≠ b' → c (a, b) ≠ c (a, b') :=
  fun a b b' hb => h.1 (a, b) (a, b') ⟨fun hh => hb (Prod.mk.inj hh).2, Or.inl rfl⟩

theorem Star.col_of {q : ℕ} (c : Fin 3 × Fin 3 → Fin q) (h : starEdge (fun e : Fin 3 × Fin 3 => (false, e.1)) (fun e : Fin 3 × Fin 3 => (true, e.2)) c) :
    ∀ a a' b, a ≠ a' → c (a, b) ≠ c (a', b) :=
  fun a a' b ha => h.1 (a, b) (a', b) ⟨fun hh => ha (Prod.mk.inj hh).1, Or.inr (Or.inr (Or.inr rfl))⟩

theorem Star.p2_of {q : ℕ} (c : Fin 3 × Fin 3 → Fin q) (h : starEdge (fun e : Fin 3 × Fin 3 => (false, e.1)) (fun e : Fin 3 × Fin 3 => (true, e.2)) c) :
    ∀ a0 a1 b0 b1 b2, a0 ≠ a1 → b0 ≠ b1 → b0 ≠ b2 → b1 ≠ b2 →
      ¬(c (a0, b0) = c (a1, b1) ∧ c (a0, b1) = c (a1, b2)) := by
  intro a0 a1 b0 b1 b2 ha h01 h02 h12
  have ha' := ha.symm
  have h10 := h01.symm
  have h20 := h02.symm
  have h21 := h12.symm
  refine h.2.1 ![(true, b0), (false, a0), (true, b1), (false, a1), (true, b2)]
    ![(a0, b0), (a0, b1), (a1, b1), (a1, b2)] ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

theorem Star.c_of {q : ℕ} (c : Fin 3 × Fin 3 → Fin q) (h : starEdge (fun e : Fin 3 × Fin 3 => (false, e.1)) (fun e : Fin 3 × Fin 3 => (true, e.2)) c) :
    ∀ a0 a1 b0 b1, a0 ≠ a1 → b0 ≠ b1 →
      ¬(c (a0, b0) = c (a1, b1) ∧ c (a1, b0) = c (a0, b1)) := by
  intro a0 a1 b0 b1 ha hb
  have ha' := ha.symm
  have hb' := hb.symm
  refine h.2.2 ![(false, a0), (true, b0), (false, a1), (true, b1)]
    ![(a0, b0), (a1, b0), (a1, b1), (a0, b1)] ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

def Star.T (x0 x1 x2 y0 y1 y2 : Fin 5) : Prop :=
  ¬(x0 = y1 ∧ x1 = y2) ∧
  ¬(y0 = x1 ∧ y1 = x2) ∧
  ¬(x0 = y2 ∧ x2 = y1) ∧
  ¬(y0 = x2 ∧ y2 = x1) ∧
  ¬(x1 = y0 ∧ x0 = y2) ∧
  ¬(y1 = x0 ∧ y0 = x2) ∧
  ¬(x1 = y2 ∧ x2 = y0) ∧
  ¬(y1 = x2 ∧ y2 = x0) ∧
  ¬(x2 = y0 ∧ x0 = y1) ∧
  ¬(y2 = x0 ∧ y0 = x1) ∧
  ¬(x2 = y1 ∧ x1 = y0) ∧
  ¬(y2 = x1 ∧ y1 = x0) ∧
  ¬(x0 = y1 ∧ y0 = x1) ∧
  ¬(x0 = y2 ∧ y0 = x2) ∧
  ¬(x1 = y2 ∧ y1 = x2)

instance Star.decT (x0 x1 x2 y0 y1 y2 : Fin 5) : Decidable (Star.T x0 x1 x2 y0 y1 y2) := by
  unfold Star.T
  infer_instance

theorem Star.T_of (c : Fin 3 × Fin 3 → Fin 5)
    (hp2 : ∀ a0 a1 b0 b1 b2, a0 ≠ a1 → b0 ≠ b1 → b0 ≠ b2 → b1 ≠ b2 →
      ¬(c (a0, b0) = c (a1, b1) ∧ c (a0, b1) = c (a1, b2)))
    (hc : ∀ a0 a1 b0 b1, a0 ≠ a1 → b0 ≠ b1 →
      ¬(c (a0, b0) = c (a1, b1) ∧ c (a1, b0) = c (a0, b1)))
    (a a' : Fin 3) (h : a ≠ a') :
    Star.T (c (a, 0)) (c (a, 1)) (c (a, 2)) (c (a', 0)) (c (a', 1)) (c (a', 2)) := by
  unfold Star.T
  exact
    ⟨hp2 a a' 0 1 2 h (by decide) (by decide) (by decide),
     hp2 a' a 0 1 2 h.symm (by decide) (by decide) (by decide),
     hp2 a a' 0 2 1 h (by decide) (by decide) (by decide),
     hp2 a' a 0 2 1 h.symm (by decide) (by decide) (by decide),
     hp2 a a' 1 0 2 h (by decide) (by decide) (by decide),
     hp2 a' a 1 0 2 h.symm (by decide) (by decide) (by decide),
     hp2 a a' 1 2 0 h (by decide) (by decide) (by decide),
     hp2 a' a 1 2 0 h.symm (by decide) (by decide) (by decide),
     hp2 a a' 2 0 1 h (by decide) (by decide) (by decide),
     hp2 a' a 2 0 1 h.symm (by decide) (by decide) (by decide),
     hp2 a a' 2 1 0 h (by decide) (by decide) (by decide),
     hp2 a' a 2 1 0 h.symm (by decide) (by decide) (by decide),
     hc a a' 0 1 h (by decide),
     hc a a' 0 2 h (by decide),
     hc a a' 1 2 h (by decide)⟩

def Star.Q3 (x0 x1 x2 y0 y1 y2 z0 z1 : Fin 5) : Prop :=
  ∀ z2, x2 ≠ z2 → y2 ≠ z2 → z0 ≠ z2 → z1 ≠ z2 →
    Star.T x0 x1 x2 z0 z1 z2 → Star.T y0 y1 y2 z0 z1 z2 → False

instance Star.decQ3 (x0 x1 x2 y0 y1 y2 z0 z1 : Fin 5) :
    Decidable (Star.Q3 x0 x1 x2 y0 y1 y2 z0 z1) := by
  unfold Star.Q3
  infer_instance

def Star.Q2 (x0 x1 x2 y0 y1 y2 z0 : Fin 5) : Prop :=
  ∀ z1, x1 ≠ z1 → y1 ≠ z1 → z0 ≠ z1 → Star.Q3 x0 x1 x2 y0 y1 y2 z0 z1

instance Star.decQ2 (x0 x1 x2 y0 y1 y2 z0 : Fin 5) :
    Decidable (Star.Q2 x0 x1 x2 y0 y1 y2 z0) := by
  unfold Star.Q2
  infer_instance

def Star.Q1 (x0 x1 x2 y0 y1 y2 : Fin 5) : Prop :=
  ∀ z0, x0 ≠ z0 → y0 ≠ z0 → Star.Q2 x0 x1 x2 y0 y1 y2 z0

instance Star.decQ1 (x0 x1 x2 y0 y1 y2 : Fin 5) :
    Decidable (Star.Q1 x0 x1 x2 y0 y1 y2) := by
  unfold Star.Q1
  infer_instance

def Star.R3 (x0 x1 x2 y0 y1 : Fin 5) : Prop :=
  ∀ y2, x2 ≠ y2 → y0 ≠ y2 → y1 ≠ y2 → Star.T x0 x1 x2 y0 y1 y2 → Star.Q1 x0 x1 x2 y0 y1 y2

instance Star.decR3 (x0 x1 x2 y0 y1 : Fin 5) : Decidable (Star.R3 x0 x1 x2 y0 y1) := by
  unfold Star.R3
  infer_instance

def Star.R2 (x0 x1 x2 y0 : Fin 5) : Prop :=
  ∀ y1, x1 ≠ y1 → y0 ≠ y1 → Star.R3 x0 x1 x2 y0 y1

instance Star.decR2 (x0 x1 x2 y0 : Fin 5) : Decidable (Star.R2 x0 x1 x2 y0) := by
  unfold Star.R2
  infer_instance

def Star.R1 (x0 x1 x2 : Fin 5) : Prop :=
  ∀ y0, x0 ≠ y0 → Star.R2 x0 x1 x2 y0

instance Star.decR1 (x0 x1 x2 : Fin 5) : Decidable (Star.R1 x0 x1 x2) := by
  unfold Star.R1
  infer_instance

def Star.S2 (x0 x1 : Fin 5) : Prop :=
  ∀ x2, x0 ≠ x2 → x1 ≠ x2 → Star.R1 x0 x1 x2

instance Star.decS2 (x0 x1 : Fin 5) : Decidable (Star.S2 x0 x1) := by
  unfold Star.S2
  infer_instance

theorem Star.no5aux : ∀ x0 x1 : Fin 5, x0 ≠ x1 → Star.S2 x0 x1 := by
  decide +kernel

theorem Star.no5 : ∀ x0 x1 : Fin 5, x0 ≠ x1 → ∀ x2, x0 ≠ x2 → x1 ≠ x2 →
    ∀ y0, x0 ≠ y0 → ∀ y1, x1 ≠ y1 → y0 ≠ y1 → ∀ y2, x2 ≠ y2 → y0 ≠ y2 → y1 ≠ y2 →
    Star.T x0 x1 x2 y0 y1 y2 →
    ∀ z0, x0 ≠ z0 → y0 ≠ z0 → ∀ z1, x1 ≠ z1 → y1 ≠ z1 → z0 ≠ z1 →
    ∀ z2, x2 ≠ z2 → y2 ≠ z2 → z0 ≠ z2 → z1 ≠ z2 →
    Star.T x0 x1 x2 z0 z1 z2 → Star.T y0 y1 y2 z0 z1 z2 → False :=
  fun x0 x1 h1 x2 h2 h3 y0 h4 y1 h5 h6 y2 h7 h8 h9 t1 z0 k1 k2 z1 k3 k4 k5 z2 k6 k7 k8 k9 t2 t3 =>
    Star.no5aux x0 x1 h1 x2 h2 h3 y0 h4 y1 h5 h6 y2 h7 h8 h9 t1 z0 k1 k2 z1 k3 k4 k5 z2 k6 k7 k8 k9 t2 t3

theorem Star.lower : ¬ colorableBipartiteThree 5 := by
  rintro ⟨c, h⟩
  have hrow := Star.row_of c h
  have hcol := Star.col_of c h
  have hp2 := Star.p2_of c h
  have hc := Star.c_of c h
  exact Star.no5 (c (0, 0)) (c (0, 1)) (hrow 0 0 1 (by decide))
    (c (0, 2)) (hrow 0 0 2 (by decide)) (hrow 0 1 2 (by decide))
    (c (1, 0)) (hcol 0 1 0 (by decide))
    (c (1, 1)) (hcol 0 1 1 (by decide)) (hrow 1 0 1 (by decide))
    (c (1, 2)) (hcol 0 1 2 (by decide)) (hrow 1 0 2 (by decide)) (hrow 1 1 2 (by decide))
    (Star.T_of c hp2 hc 0 1 (by decide))
    (c (2, 0)) (hcol 0 2 0 (by decide)) (hcol 1 2 0 (by decide))
    (c (2, 1)) (hcol 0 2 1 (by decide)) (hcol 1 2 1 (by decide)) (hrow 2 0 1 (by decide))
    (c (2, 2)) (hcol 0 2 2 (by decide)) (hcol 1 2 2 (by decide)) (hrow 2 0 2 (by decide))
    (hrow 2 1 2 (by decide))
    (Star.T_of c hp2 hc 0 2 (by decide)) (Star.T_of c hp2 hc 1 2 (by decide))

def Star.col6 : Fin 3 × Fin 3 → Fin 6 :=
  fun p => ![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]] p.1 p.2

theorem Star.up1 : ∀ a0 a1 a2 b0 b1 : Fin 3, (a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧ b0 ≠ b1) →
    ¬(Star.col6 (a0, b0) = Star.col6 (a1, b1) ∧ Star.col6 (a1, b0) = Star.col6 (a2, b1)) := by
  decide +kernel

theorem Star.up2 : ∀ a0 a1 b0 b1 b2 : Fin 3, (a0 ≠ a1 ∧ b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2) →
    ¬(Star.col6 (a0, b0) = Star.col6 (a1, b1) ∧ Star.col6 (a0, b1) = Star.col6 (a1, b2)) := by
  decide +kernel

theorem Star.upper : colorableBipartiteThree 6 :=
  ⟨Star.col6, Star.edge_of Star.col6 (by decide) (by decide)
    (fun a0 a1 a2 b0 b1 h1 h2 h3 h4 => Star.up1 a0 a1 a2 b0 b1 ⟨h1, h2, h3, h4⟩)
    (fun a0 a1 b0 b1 b2 h1 h2 h3 h4 => Star.up2 a0 a1 b0 b1 b2 ⟨h1, h2, h3, h4⟩)
    (by decide)⟩

theorem wishpool_solution : wishpool_target_prop :=
  ⟨Star.upper, Star.lower⟩
