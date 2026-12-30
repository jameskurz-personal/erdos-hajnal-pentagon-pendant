module

public import EhC5Leaf.CoreDefs
public import EhC5Leaf.ForcedEmbeddings
public import EhC5Leaf.TableAndOutside
public import EhC5Leaf.ConstantChain

/-!
# Root Library for `EhC5Leaf`: Local Combinatorial & Quantitative Core of Erdős–Hajnal for `C_5 + leaf`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Re-exports all three verified core modules plus foundational definitions:
1. `EhC5Leaf.CoreDefs`: explicit definition of `L = C_5 + leaf`, `IsInducedL`, `HasInducedL`,
   `LFree`, edge-count/degree-sequence invariants, and the 15-pair characterization lemma.
2. `EhC5Leaf.ForcedEmbeddings`: explicit 15-pair proofs of Constraints 1–3, the matching identity,
   the §6.1 ordered-`T` witnesses, the simplified two-label clique embedding for Table Row 3, the
   §6.4 Row-2 outside-role exclusion and three-label embedding, and the full-cycle reverse-arc
   witness.
3. `EhC5Leaf.TableAndOutside`: kernel-verified §6.3 table across all 5 canonical dihedral orbits
   and full 1024-completion theorem for the §9 outside-vertex test (zero `native_decide`).
4. `EhC5Leaf.ConstantChain`: §3.2 uniform-blockade `rpow` step, §3.3 record-count & 6-vertex
   counting margins, §6.5 polynomial & reversal bounds, §8 comb-width bound via `z ≥ k^(-1/2)`,
   and symbolic verification of the entire non-circular constant chain for all `λ ≥ 1`.
-/
