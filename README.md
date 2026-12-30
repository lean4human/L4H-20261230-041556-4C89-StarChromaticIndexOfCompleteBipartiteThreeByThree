# The star chromatic index of the complete bipartite graph with three vertices per part

## Original statement

The complete bipartite graph $K_{3,3}$ has star chromatic index exactly six. It admits a star edge coloring with six colors and none with five.

## Source or original work

Dvořák, Mohar and Šámal give the exact value at the end of Section 5. This identifies the graph despite the mismatched bracket in the Garden. The path and cycle convention follows the definition by @datdzrgb.

## Definitions and assumptions

A star edge coloring is proper and forbids bichromatic four-edge paths and four-cycles. Parallel edges count separately. Paths have distinct vertices and cycles have no repeated vertex apart from closure.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Star chromatic index of cubic graphs

https://www.openproblemgarden.org/op/star_chromatic_index_of_cubic_graphs

Paper 6b288bed6794c3ebf5319285 / 6 / root

SHA-256: 23e23b630283800c0b08087437f3789d04e09166bc3708aa6e36e3940b0cbc15

Open Problem Garden 37271, discussion paragraph 2, second sentence, complete bipartite example

On the other hand, it is simple to check that `$ \chi_s'(K_{3,3])=6 $`
