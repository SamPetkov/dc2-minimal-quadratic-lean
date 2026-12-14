module

public import DC2Minimal.MainDisproofAndClassical
public import Solution

public section


/-!
# Complete Axiom Audit (`#print axioms`) Across All Modules

Every exported theorem across `CanonicalWeylA2`, `KroneckerBridge`, `PureQCounterexample`,
`MainDisproofAndClassical` (68 PBW-layer theorems), and `Solution` (13 top-level universal
`RingQuot` theorems) — 81 theorems total — is audited below.
Every single theorem MUST depend strictly on a subset of the 3 standard Lean 4 / Mathlib
kernel axioms `{propext, Classical.choice, Quot.sound}` — with ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

-- Module 1: CanonicalWeylA2 (13 theorems)
#print axioms DC2Minimal.PBW.fallingFact_chu_vandermonde
#print axioms DC2Minimal.PBW.WeylA2InvXParam.ext
#print axioms DC2Minimal.PBW.WeylA2InvXParam.act_faithful
#print axioms DC2Minimal.PBW.WeylA2InvXParam.weylMul_assoc_polyZ
#print axioms DC2Minimal.PBW.WeylA2InvXParam.weylMul_assoc
#print axioms DC2Minimal.PBW.WeylA2InvXParam.algHom_ext_gens
#print axioms DC2Minimal.PBW.WeylA2Param.ext
#print axioms DC2Minimal.PBW.WeylA2Param.algHom_ext_gens
#print axioms DC2Minimal.PBW.WeylA2Param.weylA2_hom_injective
#print axioms DC2Minimal.PBW.not_surjective_of_localized_involution
#print axioms DC2Minimal.PBW.skewField_not_surjective_of_involution
#print axioms DC2Minimal.PBW.poly_eq_zero_of_eval_eq_zero
#print axioms DC2Minimal.PBW.mvPoly2_eq_zero_of_eval_eq_zero

-- Module 2: KroneckerBridge (9 theorems)
#print axioms DC2Minimal.PBW.MvQuadOp.toWeyl_mul
#print axioms DC2Minimal.PBW.MvQuadOp.comm_eq_of_slots_zero
#print axioms DC2Minimal.PBW.MvQuadOp.comm_eq_of_kron
#print axioms DC2Minimal.PBW.formalQuadOp_comm_of_kron
#print axioms DC2Minimal.PBW.formalQuadOp_comm_formal_Q
#print axioms DC2Minimal.PBW.formalQuadOp_comm_canonical_Q
#print axioms DC2Minimal.PBW.TildeTauData.weylRelations_of_kron
#print axioms DC2Minimal.PBW.TildeTauData.involutive_of_kron
#print axioms DC2Minimal.PBW.TildeTauData.fixes_formalQuadOp_of_kron

-- Module 3: PureQCounterexample (20 theorems)
#print axioms DC2Minimal.PBW.bracket_Phat_Xhat_hbar
#print axioms DC2Minimal.PBW.bracket_Zhat_Qhat_hbar
#print axioms DC2Minimal.PBW.comm_Xhat_Qhat_hbar
#print axioms DC2Minimal.PBW.comm_Phat_Zhat_hbar
#print axioms DC2Minimal.PBW.comm_Zhat_Xhat_hbar
#print axioms DC2Minimal.PBW.comm_Phat_Qhat_hbar
#print axioms DC2Minimal.PBW.weylRelations_pureQ_hbar
#print axioms DC2Minimal.PBW.bracket_Phat_Xhat_Q
#print axioms DC2Minimal.PBW.bracket_Zhat_Qhat_Q
#print axioms DC2Minimal.PBW.comm_Xhat_Qhat_Q
#print axioms DC2Minimal.PBW.comm_Phat_Zhat_Q
#print axioms DC2Minimal.PBW.comm_Phat_Qhat_Q
#print axioms DC2Minimal.PBW.comm_Zhat_Xhat_Q
#print axioms DC2Minimal.PBW.weylRelations_pureQ
#print axioms DC2Minimal.PBW.tildeTau_Q_X
#print axioms DC2Minimal.PBW.tildeTau_Q_involutive
#print axioms DC2Minimal.PBW.tildeTau_Q_fixes_Xhat
#print axioms DC2Minimal.PBW.tildeTau_Q_fixes_Qhat
#print axioms DC2Minimal.PBW.tildeTau_Q_fixes_Phat
#print axioms DC2Minimal.PBW.tildeTau_Q_fixes_Zhat

-- Module 4: MainDisproofAndClassical (26 theorems)
#print axioms DC2Minimal.PBW.weylRelations_K
#print axioms DC2Minimal.PBW.weylRelations_formal_K
#print axioms DC2Minimal.PBW.tildeTau_X
#print axioms DC2Minimal.PBW.tildeTau_involutive
#print axioms DC2Minimal.PBW.tildeTau_fixes_Xhat
#print axioms DC2Minimal.PBW.tildeTau_fixes_Qhat
#print axioms DC2Minimal.PBW.tildeTau_fixes_Phat
#print axioms DC2Minimal.PBW.tildeTau_fixes_Zhat
#print axioms DC2Minimal.PBW.dc2CounterexampleEnd_injective
#print axioms DC2Minimal.PBW.dc2CounterexampleEnd_not_surjective
#print axioms DC2Minimal.PBW.not_dixmier_conjecture_2
#print axioms DC2Minimal.PBW.dc2CounterexampleEnd_not_skewField_surjective
#print axioms DC2Minimal.PBW.dc2CounterexampleEndFormal_not_surjective
#print axioms DC2Minimal.PBW.support_toWeyl_Q_eq
#print axioms DC2Minimal.PBW.dc2CounterexampleEnd_termCounts
#print axioms DC2Minimal.PBW.dc2CounterexampleEnd_momentumDegrees
#print axioms DC2Minimal.PBW.dc2CounterexampleEnd_totalDegrees
#print axioms DC2Minimal.PBW.coeff1_comm_eq_poissonBracket
#print axioms DC2Minimal.PBW.classical_poisson_brackets_Q
#print axioms DC2Minimal.PBW.classical_poisson_brackets
#print axioms DC2Minimal.PBW.classicalMap_jacDet_eq_one
#print axioms DC2Minimal.PBW.classicalMap_collision
#print axioms DC2Minimal.PBW.classicalMap_no_polynomial_inverse
#print axioms DC2Minimal.PBW.not_jacobian_conjecture_4
#print axioms DC2Minimal.PBW.not_poisson_conjecture_2
#print axioms DC2Minimal.PBW.linear_momentum_reduces_to_JC2

-- Top-level Universal RingQuot / Solution Theorems (13 theorems)
#print axioms DC2Minimal.not_dixmier_conjecture_2
#print axioms DC2Minimal.not_jacobian_conjecture_4
#print axioms DC2Minimal.not_poisson_conjecture_2
#print axioms DC2Minimal.linear_momentum_reduces_to_JC2
#print axioms DC2Minimal.pbwEval_injective
#print axioms DC2Minimal.dc2CounterexampleEnd_injective
#print axioms DC2Minimal.dc2CounterexampleEnd_not_surjective
#print axioms DC2Minimal.tildeTau_X
#print axioms DC2Minimal.tildeTau_involutive
#print axioms DC2Minimal.dc2CounterexampleEnd_not_skewField_surjective
#print axioms DC2Minimal.dc2CounterexampleEndFormal_not_surjective
#print axioms DC2Minimal.dc2CounterexampleEndFormal_eval_one
#print axioms DC2Minimal.dc2CounterexampleEnd_pbw_certificates
