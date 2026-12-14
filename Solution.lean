module

public import DC2Minimal

@[expose] public section

/-! Public exports of the DC2Minimal library. See README.md for their hypotheses. -/

namespace DC2Minimal

universe u v

/-! ### Concrete Witness Definitions -/

/-- Witness endomorphism `φ_K : A₂(K) →ₐ[K] A₂(K)` (minimal quadratic momentum `(2, 2, 2, 2)`). -/
noncomputable def dc2CounterexampleEnd (K : Type u) [Field K] [CharZero K] :
    WeylA2 K →ₐ[K] WeylA2 K :=
  Bridge.dc2End K

/-- Witness all-orders formal-`ħ` polynomial deformation `φ_{K,ħ} : A₂(K[ħ]) →ₐ[K[ħ]] A₂(K[ħ])`. -/
noncomputable def dc2CounterexampleEndFormal (K : Type u) [Field K] [CharZero K] :
    WeylA2Formal K →ₐ[Polynomial K] WeylA2Formal K :=
  Bridge.dc2EndFormal K

/-- Witness localized order-2 involution `tildeTau K : A₂(K)[x⁻¹] →ₐ[K] A₂(K)[x⁻¹]`. -/
noncomputable def tildeTau (K : Type u) [Field K] [CharZero K] :
    WeylA2InvX K →ₐ[K] WeylA2InvX K :=
  Bridge.tildeTauMap K

/-! ### Proved Flagship Theorems -/

theorem not_dixmier_conjecture_2 (K : Type u) [Field K] [CharZero K] :
    ¬ DixmierConjecture2 K :=
  Bridge.not_dc2 K

theorem not_jacobian_conjecture_4 (K : Type u) [Field K] [CharZero K] :
    ¬ JacobianConjecture4 K :=
  Bridge.not_jc4 K

theorem not_poisson_conjecture_2 (K : Type u) [Field K] [CharZero K] :
    ¬ PoissonConjecture2 K :=
  Bridge.not_pc2 K

theorem linear_momentum_reduces_to_JC2 {K : Type u} [Field K] [CharZero K]
    (φ : WeylA2 K →ₐ[K] WeylA2 K)
    (f g aP bP cP aZ bZ cZ : MvPolynomial (Fin 2) K)
    (hX : φ WeylA2Param.X = mvXQToWeyl f)
    (hQ : φ WeylA2Param.Q = mvXQToWeyl g)
    (hP : φ WeylA2Param.P =
      mvXQToWeyl aP * WeylA2Param.P + mvXQToWeyl bP * WeylA2Param.Z + mvXQToWeyl cP)
    (hZ : φ WeylA2Param.Z =
      mvXQToWeyl aZ * WeylA2Param.P + mvXQToWeyl bZ * WeylA2Param.Z + mvXQToWeyl cZ) :
    IsUnit (mvDeriv2 0 f * mvDeriv2 1 g - mvDeriv2 1 f * mvDeriv2 0 g) :=
  Bridge.linear_momentum_jc2 φ f g aP bP cP aZ bZ cZ hX hQ hP hZ

theorem pbwEval_injective (K : Type u) [CommRing K] :
    Function.Injective (pbwEval (K := K)) :=
  Bridge.pbwEval_injective K

theorem dc2CounterexampleEnd_injective (K : Type u) [Field K] [CharZero K] :
    Function.Injective (dc2CounterexampleEnd K) :=
  Bridge.dc2End_injective K

theorem dc2CounterexampleEnd_not_surjective (K : Type u) [Field K] [CharZero K] :
    (∀ a : WeylA2 K, dc2CounterexampleEnd K a ≠ WeylA2Param.X) ∧
    ¬ Function.Surjective (dc2CounterexampleEnd K) :=
  Bridge.dc2End_not_surjective K

theorem tildeTau_X (K : Type u) [Field K] [CharZero K] :
    tildeTau K WeylA2InvXParam.X = -WeylA2InvXParam.X :=
  Bridge.tildeTauMap_X K

theorem tildeTau_involutive (K : Type u) [Field K] [CharZero K] :
    (tildeTau K).comp (tildeTau K) = AlgHom.id K (WeylA2InvX K) :=
  Bridge.tildeTauMap_involutive K

theorem dc2CounterexampleEnd_not_skewField_surjective (K : Type u) [Field K] [CharZero K]
    {D : Type v} [DivisionRing D] [Algebra K D]
    (j : WeylA2InvX K →ₐ[K] D) (τD : D →ₐ[K] D)
    (hjX : j WeylA2InvXParam.X ≠ 0)
    (hext : ∀ u : WeylA2InvX K, τD (j u) = j (tildeTau K u)) :
    (∀ u ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D),
      u⁻¹ ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    (∀ a : WeylA2 K,
      j (embedInvX (dc2CounterexampleEnd K a)) ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    j WeylA2InvXParam.X ∉ RingHom.eqLocus τD.toRingHom (RingHom.id D) :=
  Bridge.dc2End_not_skewField_surjective K j τD hjX hext

theorem dc2CounterexampleEndFormal_not_surjective (K : Type u) [Field K] [CharZero K] :
    ¬ Function.Surjective (dc2CounterexampleEndFormal K) :=
  Bridge.dc2EndFormal_not_surjective K

theorem dc2CounterexampleEndFormal_eval_one (K : Type u) [Field K] [CharZero K]
    (A : WeylA2Formal K) :
    evalFormalAtOne K (dc2CounterexampleEndFormal K A) =
    dc2CounterexampleEnd K (evalFormalAtOne K A) :=
  Bridge.dc2EndFormal_eval_one K A

theorem dc2CounterexampleEnd_pbw_certificates (K : Type u) [Field K] [CharZero K] :
    ∃ cX cQ cP cZ : PolyMonom4 →₀ K,
      pbwEval cX = dc2CounterexampleEnd K WeylA2Param.X ∧
      pbwEval cQ = dc2CounterexampleEnd K WeylA2Param.Q ∧
      pbwEval cP = dc2CounterexampleEnd K WeylA2Param.P ∧
      pbwEval cZ = dc2CounterexampleEnd K WeylA2Param.Z ∧
      cX.support.card = 324 ∧ cQ.support.card = 463 ∧
      cP.support.card = 707 ∧ cZ.support.card = 538 ∧
      cX.support.sup PolyMonom4.momDeg = 2 ∧ cQ.support.sup PolyMonom4.momDeg = 2 ∧
      cP.support.sup PolyMonom4.momDeg = 2 ∧ cZ.support.sup PolyMonom4.momDeg = 2 ∧
      cX.support.sup PolyMonom4.totalDeg = 27 ∧ cQ.support.sup PolyMonom4.totalDeg = 29 ∧
      cP.support.sup PolyMonom4.totalDeg = 32 ∧ cZ.support.sup PolyMonom4.totalDeg = 30 :=
  Bridge.dc2End_pbw_certificates K

end DC2Minimal
