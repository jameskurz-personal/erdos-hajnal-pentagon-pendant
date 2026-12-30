module

import EhC5Leaf
import PalomarSolution

/-!
# Axiom Audit for `EhC5Leaf` (42 Core Theorems + 20 Palomar Twins = 62 Audited Declarations)

Verifies that every theorem in `EhC5Leaf` and `PalomarEhC5Leaf` depends exclusively on the
standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`,
zero `native_decide`, and zero custom axioms.
-/

-- CoreDefs (6)
#print axioms EhC5Leaf.LAdj_irrefl
#print axioms EhC5Leaf.LAdj_symm
#print axioms EhC5Leaf.LAdj_edge_count
#print axioms EhC5Leaf.LAdj_degree
#print axioms EhC5Leaf.isInducedL_of_pairs
#print axioms EhC5Leaf.fin6_injective_of_ne

-- ForcedEmbeddings (10)
#print axioms EhC5Leaf.constraint1_forces_L
#print axioms EhC5Leaf.constraint2_forces_L
#print axioms EhC5Leaf.constraint3_forces_L
#print axioms EhC5Leaf.matching_identity_forces_L
#print axioms EhC5Leaf.ordered_T_diag1_forces_L
#print axioms EhC5Leaf.ordered_T_diag0_forces_L
#print axioms EhC5Leaf.row3_two_label_clique_forces_L
#print axioms EhC5Leaf.row2_outside_role4_cannot_see_y
#print axioms EhC5Leaf.row2_three_label_forces_L
#print axioms EhC5Leaf.full_cycle_reverse_arc_forces_L

-- TableAndOutside (16)
#print axioms EhC5Leaf.isInducedL_of_isInducedL18
#print axioms EhC5Leaf.section63_table_check_bool
#print axioms EhC5Leaf.section63_table_all_rows_certified
#print axioms EhC5Leaf.outsideAdjG_irrefl
#print axioms EhC5Leaf.outsideAdjJ_symm
#print axioms EhC5Leaf.outsideAdjG_symm
#print axioms EhC5Leaf.section9_row1_no_chord
#print axioms EhC5Leaf.section9_row2_chord02_v0
#print axioms EhC5Leaf.section9_row3_chord02_v2
#print axioms EhC5Leaf.section9_row4_chord02_no03
#print axioms EhC5Leaf.section9_row5_chord02_c03
#print axioms EhC5Leaf.section9_outside_chord02
#print axioms EhC5Leaf.shift11_injective
#print axioms EhC5Leaf.outsideAdjG_shift11
#print axioms EhC5Leaf.hasInducedL_of_shift11
#print axioms EhC5Leaf.section9_outside_all_1024_completions

-- ConstantChain (10)
#print axioms EhC5Leaf.section32_uniform_blockade_rpow
#print axioms EhC5Leaf.nat_r_sq_le_pow_two
#print axioms EhC5Leaf.section33_record_bound_margin
#print axioms EhC5Leaf.section33_six_vertex_margin
#print axioms EhC5Leaf.section65_poly_bounds
#print axioms EhC5Leaf.section8_comb_width_bound
#print axioms EhC5Leaf.bSeq_ge_one
#print axioms EhC5Leaf.section65_reversal_chain
#print axioms EhC5Leaf.constant_chain_core
#print axioms EhC5Leaf.constant_chain_all_inequalities

-- Palomar Twins (20)
#print axioms PalomarEhC5Leaf.LAdj_edge_count
#print axioms PalomarEhC5Leaf.LAdj_degree
#print axioms PalomarEhC5Leaf.isInducedL_of_pairs
#print axioms PalomarEhC5Leaf.constraint1_forces_L
#print axioms PalomarEhC5Leaf.constraint2_forces_L
#print axioms PalomarEhC5Leaf.constraint3_forces_L
#print axioms PalomarEhC5Leaf.matching_identity_forces_L
#print axioms PalomarEhC5Leaf.ordered_T_diag1_forces_L
#print axioms PalomarEhC5Leaf.row3_two_label_clique_forces_L
#print axioms PalomarEhC5Leaf.row2_outside_role4_cannot_see_y
#print axioms PalomarEhC5Leaf.row2_three_label_forces_L
#print axioms PalomarEhC5Leaf.full_cycle_reverse_arc_forces_L
#print axioms PalomarEhC5Leaf.section63_table_all_rows_certified
#print axioms PalomarEhC5Leaf.section9_outside_all_1024_completions
#print axioms PalomarEhC5Leaf.section32_uniform_blockade_rpow
#print axioms PalomarEhC5Leaf.section33_record_bound_margin
#print axioms PalomarEhC5Leaf.section33_six_vertex_margin
#print axioms PalomarEhC5Leaf.section65_poly_bounds
#print axioms PalomarEhC5Leaf.section8_comb_width_bound
#print axioms PalomarEhC5Leaf.constant_chain_all_inequalities
