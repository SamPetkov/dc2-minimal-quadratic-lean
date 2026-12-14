module

public import DC2Minimal.PureQCounterexample
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Unconditional Disproof of `DC₂(K)`, `PC₂(K)`, and `JC₄(K)` Over Every Characteristic-Zero Field `K`

This module assembles the main theorems of our formalization from the pure-kernel verified
2,032-term pure-`ℚ` counterexample in `PureQCounterexample`:

1. **Base Change to Every Characteristic-Zero Field `K` (`[Field K] [CharZero K]`):**
   - `dc2CounterexampleEnd K : WeylA2 K →ₐ[K] WeylA2 K` (canonical `ħ = 1` second Weyl algebra)
   - `dc2CounterexampleEnd_injective K : Function.Injective (dc2CounterexampleEnd K)`
   - `dc2CounterexampleEnd_not_surjective K : ¬ Function.Surjective (dc2CounterexampleEnd K)`
   - **`not_dixmier_conjecture_2 (K : Type*) [Field K] [CharZero K] : ¬ DixmierConjecture2 K`**
   - **`dc2CounterexampleEnd_not_skewField_surjective`**: non-birationality in every Ore skew-field
     extension `Frac(A₂(K))`
   - **`dc2CounterexampleEnd_formal_hbar K` & `dc2CounterexampleEnd_formal_hbar_not_surjective K`**:
     all-orders formal-`ħ` polynomial deformation in `WeylA2Formal K = A₂(K[ħ])`

2. **Exact Structural Certificates on the Actual Canonical Operators `Xhat K, Qhat K, Phat K, Zhat K`:**
   - Exact PBW support cardinalities `(324, 463, 707, 538)`, sum `= 2,032`
   - Exact momentum degrees `deg_{p,z} = (2, 2, 2, 2)`
   - Exact total degrees `(27, 29, 32, 30)` (max total degree `32`)

3. **Classical Limit `PC₂(K)` & `JC₄(K)` Refutation Over Every `[Field K] [CharZero K]`:**
   - Exact semiclassical limit theorem: `ħ¹`-coefficient of `[A, B]` in `WeylA2Formal ℚ` equals the
     canonical Poisson bracket `{A₀, B₀}` on `ℚ[x, q, p, z]`, giving all 6 canonical Poisson brackets
     with ZERO additional kernel search.
   - Exact Jacobian determinant `(jacMatrix (classicalMap K)).det = 1` identically in
     `MvPolynomial (Fin 4) K` via `J * Ω * Jᵀ = Ω` plus `det J(1, 1, 0, 0) = 1 ≠ -1`.
   - Exact `ℚ⁴` collision `P1 = (1, 1, 0, 0) ≠ P2 = (-1, 3, p₂, z₂)` mapped to `K⁴` with
     `Φ_cl(P1) = Φ_cl(P2)` -> **`not_jacobian_conjecture_4 K`** and **`not_poisson_conjecture_2 K`**.

4. **Sharp Minimal Nonlinear Momentum-Degree Contrast (`deg_{p,z} ≤ 1` vs `(2, 2, 2, 2)`):**
   - `linear_momentum_reduces_to_JC2`: any `φ : WeylA2 K →ₐ[K] WeylA2 K` with
     `deg_{p,z}(φ X) = deg_{p,z}(φ Q) = 0` and `deg_{p,z}(φ P), deg_{p,z}(φ Z) ≤ 1` restricts on
     `K[x, q]` to a 2D Keller map (`IsUnit (∂_x f ∂_q g - ∂_q f ∂_x g)`), reducing to `JC₂(K)`.
   - Contrasted with our sharp minimal nonlinear momentum degree `(2, 2, 2, 2)` (vs. Daniil Kiselev's
     Dec 6, 2026 `(0, 4, 6, 10)`, deg `68`, `6,977`-term first disproof of `DC₂(K)`,
     `doi:10.5281/zenodo.24897505`, `github.com/DaniilKi/a2-weyl-self-embedding`).

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace DC2Minimal.PBW

/-! ### Section 1: Base Change to Every Characteristic-Zero Field `K` & Unconditional `¬ DC₂(K)` -/

section BaseChangeAndDC2

variable (K : Type*) [Field K] [CharZero K]

noncomputable section

/-- Canonical base-change ring homomorphism `A₂(ℚ) →+* A₂(K)`. -/
def ratCastToWeyl : WeylA2 ℚ →+* WeylA2 K :=
  WeylA2Param.mapBaseHom (Rat.castHom K) (by simp)

/-- Canonical base-change ring homomorphism `A₂(ℚ)[x⁻¹] →+* A₂(K)[x⁻¹]`. -/
def ratCastToWeylInvX : WeylA2InvX ℚ →+* WeylA2InvX K :=
  WeylA2InvXParam.mapBaseInvXHom (Rat.castHom K) (by simp)

/-- Canonical base-change ring homomorphism `A₂(ℚ[ħ]) →+* A₂(K[ħ])`. -/
def ratCastToWeylFormal : WeylA2Formal ℚ →+* WeylA2Formal K :=
  WeylA2Param.mapBaseHom (Polynomial.mapRingHom (Rat.castHom K)) (by simp)

/-- Evaluation `A₂(K[ħ]) →+* A₂(K)` sending `ħ ↦ 1`. -/
def evalFormalAtOneK : WeylA2Formal K →+* WeylA2 K :=
  WeylA2Param.mapBaseHom (Polynomial.evalRingHom (1 : K)) (by simp)

lemma ratCastToWeyl_X : ratCastToWeyl K WeylA2Param.X = WeylA2Param.X := by
  simp [ratCastToWeyl, WeylA2Param.X]

lemma ratCastToWeyl_Q : ratCastToWeyl K WeylA2Param.Q = WeylA2Param.Q := by
  simp [ratCastToWeyl, WeylA2Param.Q]

lemma ratCastToWeyl_P : ratCastToWeyl K WeylA2Param.P = WeylA2Param.P := by
  simp [ratCastToWeyl, WeylA2Param.P]

lemma ratCastToWeyl_Z : ratCastToWeyl K WeylA2Param.Z = WeylA2Param.Z := by
  simp [ratCastToWeyl, WeylA2Param.Z]

lemma ratCastToWeylInvX_X : ratCastToWeylInvX K WeylA2InvXParam.X = WeylA2InvXParam.X := by
  simp [ratCastToWeylInvX, WeylA2InvXParam.X]

lemma ratCastToWeylInvX_Xinv : ratCastToWeylInvX K WeylA2InvXParam.Xinv = WeylA2InvXParam.Xinv := by
  simp [ratCastToWeylInvX, WeylA2InvXParam.Xinv]

lemma ratCastToWeylInvX_Q : ratCastToWeylInvX K WeylA2InvXParam.Q = WeylA2InvXParam.Q := by
  simp [ratCastToWeylInvX, WeylA2InvXParam.Q]

lemma ratCastToWeylInvX_P : ratCastToWeylInvX K WeylA2InvXParam.P = WeylA2InvXParam.P := by
  simp [ratCastToWeylInvX, WeylA2InvXParam.P]

lemma ratCastToWeylInvX_Z : ratCastToWeylInvX K WeylA2InvXParam.Z = WeylA2InvXParam.Z := by
  simp [ratCastToWeylInvX, WeylA2InvXParam.Z]

lemma embedInvX_ratCastToWeyl (A : WeylA2 ℚ) :
    WeylA2Param.embedInvX (ratCastToWeyl K A) = ratCastToWeylInvX K (WeylA2Param.embedInvX A) := by
  rw [WeylA2Param.eq_sum_single A]
  unfold Finsupp.sum
  simp only [map_sum, ratCastToWeyl, ratCastToWeylInvX, WeylA2Param.mapBaseHom_single,
             WeylA2Param.embedInvX_single, WeylA2InvXParam.mapBaseInvXHom_single]

/-- The four minimal quadratic-momentum generators over any characteristic-zero field `K`. -/
def Xhat : WeylA2 K := ratCastToWeyl K Xhat_Q
def Qhat : WeylA2 K := ratCastToWeyl K Qhat_Q
def Phat : WeylA2 K := ratCastToWeyl K Phat_Q
def Zhat : WeylA2 K := ratCastToWeyl K Zhat_Q

/-- The four all-orders formal-`ħ` generators over any characteristic-zero field `K`. -/
def XhatFormal : WeylA2Formal K := ratCastToWeylFormal K Xhat_hbar
def QhatFormal : WeylA2Formal K := ratCastToWeylFormal K Qhat_hbar
def PhatFormal : WeylA2Formal K := ratCastToWeylFormal K Phat_hbar
def ZhatFormal : WeylA2Formal K := ratCastToWeylFormal K Zhat_hbar

lemma evalFormalAtOneK_ratCast (A : WeylA2Formal ℚ) :
    evalFormalAtOneK K (ratCastToWeylFormal K A) = ratCastToWeyl K (evalFormalAt 1 A) := by
  rw [WeylA2Param.eq_sum_single A]
  unfold Finsupp.sum
  simp only [map_sum, evalFormalAtOneK, ratCastToWeylFormal, ratCastToWeyl, evalFormalAt,
             WeylA2Param.mapBaseHom_single]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  change (Polynomial.map (Rat.castHom K) (A.toFinsupp m)).eval (1 : K) =
    (Rat.castHom K) ((A.toFinsupp m).eval (1 : ℚ))
  rw [Polynomial.eval_map, ← map_one (Rat.castHom K), Polynomial.eval₂_at_apply]

theorem weylRelations_K :
    WeylA2InvXParam.WeylRelationsParam (1 : K) (Xhat K) (Qhat K) (Phat K) (Zhat K) := by
  refine
    { bracket_P_X := ?_
      bracket_Z_Q := ?_
      comm_X_Q := ?_
      comm_P_Z := ?_
      comm_P_Q := ?_
      comm_Z_X := ?_ }
  · have h := congrArg (ratCastToWeyl K) bracket_Phat_Xhat_Q
    simpa only [Xhat, Phat, map_sub, map_mul, map_one] using h
  · have h := congrArg (ratCastToWeyl K) bracket_Zhat_Qhat_Q
    simpa only [Qhat, Zhat, map_sub, map_mul, map_one] using h
  · have h := congrArg (ratCastToWeyl K) comm_Xhat_Qhat_Q
    simpa only [Xhat, Qhat, map_mul] using h
  · have h := congrArg (ratCastToWeyl K) comm_Phat_Zhat_Q
    simpa only [Phat, Zhat, map_mul] using h
  · have h := congrArg (ratCastToWeyl K) comm_Phat_Qhat_Q
    simpa only [Phat, Qhat, map_mul] using h
  · have h := congrArg (ratCastToWeyl K) comm_Zhat_Xhat_Q
    simpa only [Zhat, Xhat, map_mul] using h

theorem weylRelations_formal_K :
    WeylA2InvXParam.WeylRelationsParam (Polynomial.X : Polynomial K)
      (XhatFormal K) (QhatFormal K) (PhatFormal K) (ZhatFormal K) := by
  have halgX : ratCastToWeylFormal K (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X) =
      algebraMap (Polynomial K) (WeylA2Formal K) Polynomial.X := by
    change WeylA2Param.mapBaseHom (Polynomial.mapRingHom (Rat.castHom K)) _
      (WeylA2Param.single PolyMonom4.one Polynomial.X) =
      WeylA2Param.single PolyMonom4.one Polynomial.X
    rw [WeylA2Param.mapBaseHom_single]
    simp
  refine
    { bracket_P_X := ?_
      bracket_Z_Q := ?_
      comm_X_Q := ?_
      comm_P_Z := ?_
      comm_P_Q := ?_
      comm_Z_X := ?_ }
  · have h := congrArg (ratCastToWeylFormal K) bracket_Phat_Xhat_hbar
    simpa only [XhatFormal, PhatFormal, map_sub, map_mul, halgX] using h
  · have h := congrArg (ratCastToWeylFormal K) bracket_Zhat_Qhat_hbar
    simpa only [QhatFormal, ZhatFormal, map_sub, map_mul, halgX] using h
  · have h := congrArg (ratCastToWeylFormal K) comm_Xhat_Qhat_hbar
    simpa only [XhatFormal, QhatFormal, map_mul] using h
  · have h := congrArg (ratCastToWeylFormal K) comm_Phat_Zhat_hbar
    simpa only [PhatFormal, ZhatFormal, map_mul] using h
  · have h := congrArg (ratCastToWeylFormal K) comm_Phat_Qhat_hbar
    simpa only [PhatFormal, QhatFormal, map_mul] using h
  · have h := congrArg (ratCastToWeylFormal K) comm_Zhat_Xhat_hbar
    simpa only [ZhatFormal, XhatFormal, map_mul] using h

/-- The minimal quadratic-momentum `DC₂(K)` counterexample endomorphism `φ_K : A₂(K) →ₐ[K] A₂(K)`. -/
def dc2CounterexampleEnd : WeylA2 K →ₐ[K] WeylA2 K :=
  WeylA2Param.liftWeylA2Param (Xhat K) (Qhat K) (Phat K) (Zhat K) (weylRelations_K K)

/-- The all-orders formal-`ħ` polynomial counterexample endomorphism `φ_{K,ħ} : A₂(K[ħ]) →ₐ[K[ħ]] A₂(K[ħ])`. -/
def dc2CounterexampleEndFormal : WeylA2Formal K →ₐ[Polynomial K] WeylA2Formal K :=
  WeylA2Param.liftWeylA2Param (XhatFormal K) (QhatFormal K) (PhatFormal K) (ZhatFormal K)
    (weylRelations_formal_K K)

/-- Base-changed localized order-2 involution `tildeTau K : A₂(K)[x⁻¹] →ₐ[K] A₂(K)[x⁻¹]`. -/
def tildeTau : WeylA2InvX K →ₐ[K] WeylA2InvX K :=
  WeylA2InvXParam.liftWeylA2InvXParam
    (ratCastToWeylInvX K (tildeTau_Q WeylA2InvXParam.X))
    (ratCastToWeylInvX K (tildeTau_Q WeylA2InvXParam.Xinv))
    (ratCastToWeylInvX K (tildeTau_Q WeylA2InvXParam.Q))
    (ratCastToWeylInvX K (tildeTau_Q WeylA2InvXParam.P))
    (ratCastToWeylInvX K (tildeTau_Q WeylA2InvXParam.Z))
    (by rw [← map_mul, ← map_mul, WeylA2InvXParam.X_mul_Xinv, map_one, map_one])
    (by rw [← map_mul, ← map_mul, WeylA2InvXParam.Xinv_mul_X, map_one, map_one])
    { bracket_P_X := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_sub (ratCastToWeylInvX K), ← map_mul tildeTau_Q, ← map_mul tildeTau_Q,
            ← map_sub tildeTau_Q, WeylA2InvXParam.bracket_P_X, map_one, map_one, map_one]
        exact (map_one (algebraMap K (WeylA2InvX K))).symm
      bracket_Z_Q := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_sub (ratCastToWeylInvX K), ← map_mul tildeTau_Q, ← map_mul tildeTau_Q,
            ← map_sub tildeTau_Q, WeylA2InvXParam.bracket_Z_Q, map_one, map_one, map_one]
        exact (map_one (algebraMap K (WeylA2InvX K))).symm
      comm_X_Q := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_mul tildeTau_Q, ← map_mul tildeTau_Q, WeylA2InvXParam.comm_X_Q]
      comm_P_Z := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_mul tildeTau_Q, ← map_mul tildeTau_Q, WeylA2InvXParam.comm_P_Z]
      comm_P_Q := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_mul tildeTau_Q, ← map_mul tildeTau_Q, WeylA2InvXParam.comm_P_Q]
      comm_Z_X := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_mul tildeTau_Q, ← map_mul tildeTau_Q, WeylA2InvXParam.comm_Z_X] }

lemma tildeTau_comm_ratCast (u : WeylA2InvX ℚ) :
    tildeTau K (ratCastToWeylInvX K u) = ratCastToWeylInvX K (tildeTau_Q u) := by
  have hX : tildeTau K (ratCastToWeylInvX K WeylA2InvXParam.X) =
      ratCastToWeylInvX K (tildeTau_Q WeylA2InvXParam.X) := by
    rw [ratCastToWeylInvX_X]; exact WeylA2InvXParam.liftWeylA2InvXParam_X _ _ _ _ _ _ _ _
  have hXi : tildeTau K (ratCastToWeylInvX K WeylA2InvXParam.Xinv) =
      ratCastToWeylInvX K (tildeTau_Q WeylA2InvXParam.Xinv) := by
    rw [ratCastToWeylInvX_Xinv]; exact WeylA2InvXParam.liftWeylA2InvXParam_Xinv _ _ _ _ _ _ _ _
  have hQ : tildeTau K (ratCastToWeylInvX K WeylA2InvXParam.Q) =
      ratCastToWeylInvX K (tildeTau_Q WeylA2InvXParam.Q) := by
    rw [ratCastToWeylInvX_Q]; exact WeylA2InvXParam.liftWeylA2InvXParam_Q _ _ _ _ _ _ _ _
  have hP : tildeTau K (ratCastToWeylInvX K WeylA2InvXParam.P) =
      ratCastToWeylInvX K (tildeTau_Q WeylA2InvXParam.P) := by
    rw [ratCastToWeylInvX_P]; exact WeylA2InvXParam.liftWeylA2InvXParam_P _ _ _ _ _ _ _ _
  have hZ : tildeTau K (ratCastToWeylInvX K WeylA2InvXParam.Z) =
      ratCastToWeylInvX K (tildeTau_Q WeylA2InvXParam.Z) := by
    rw [ratCastToWeylInvX_Z]; exact WeylA2InvXParam.liftWeylA2InvXParam_Z _ _ _ _ _ _ _ _
  have hscal : ∀ r : ℚ, tildeTau K (ratCastToWeylInvX K (algebraMap ℚ (WeylA2InvX ℚ) r)) =
      ratCastToWeylInvX K (tildeTau_Q (algebraMap ℚ (WeylA2InvX ℚ) r)) := fun r => by
    rw [AlgHom.commutes]
    have h1 : ratCastToWeylInvX K (algebraMap ℚ (WeylA2InvX ℚ) r) =
        algebraMap K (WeylA2InvX K) (Rat.castHom K r) := by
      change WeylA2InvXParam.mapBaseInvXHom (Rat.castHom K) _ (WeylA2InvXParam.single Monom4.one r) =
        WeylA2InvXParam.single Monom4.one (Rat.castHom K r)
      exact WeylA2InvXParam.mapBaseInvXHom_single _ _ _ _
    rw [h1, AlgHom.commutes]
  have hXpow : ∀ a : ℤ,
      tildeTau K (ratCastToWeylInvX K (WeylA2InvXParam.zpowWithInv WeylA2InvXParam.X WeylA2InvXParam.Xinv a)) =
      ratCastToWeylInvX K (tildeTau_Q (WeylA2InvXParam.zpowWithInv WeylA2InvXParam.X WeylA2InvXParam.Xinv a)) := fun a => by
    cases a with
    | ofNat n =>
      change tildeTau K (ratCastToWeylInvX K (WeylA2InvXParam.X ^ n)) =
        ratCastToWeylInvX K (tildeTau_Q (WeylA2InvXParam.X ^ n))
      simp only [map_pow, hX]
    | negSucc n =>
      change tildeTau K (ratCastToWeylInvX K (WeylA2InvXParam.Xinv ^ (n + 1))) =
        ratCastToWeylInvX K (tildeTau_Q (WeylA2InvXParam.Xinv ^ (n + 1)))
      simp only [map_pow, hXi]
  rw [WeylA2InvXParam.eq_sum_single u]
  unfold Finsupp.sum
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [WeylA2InvXParam.single_eq_gen_prod]
  simp only [map_mul, map_pow, hscal, hXpow, hQ, hP, hZ]

theorem tildeTau_X : tildeTau K WeylA2InvXParam.X = -WeylA2InvXParam.X := by
  rw [← ratCastToWeylInvX_X K, tildeTau_comm_ratCast, tildeTau_Q_X, map_neg, ratCastToWeylInvX_X]

theorem tildeTau_involutive : (tildeTau K).comp (tildeTau K) = AlgHom.id K (WeylA2InvX K) := by
  apply WeylA2InvXParam.algHom_ext_gens
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ratCastToWeylInvX_X K,
               tildeTau_comm_ratCast]
    have h := congrArg (fun f => f WeylA2InvXParam.X) tildeTau_Q_involutive
    simpa [AlgHom.comp_apply] using congrArg (ratCastToWeylInvX K) h
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ratCastToWeylInvX_Q K,
               tildeTau_comm_ratCast]
    have h := congrArg (fun f => f WeylA2InvXParam.Q) tildeTau_Q_involutive
    simpa [AlgHom.comp_apply] using congrArg (ratCastToWeylInvX K) h
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ratCastToWeylInvX_P K,
               tildeTau_comm_ratCast]
    have h := congrArg (fun f => f WeylA2InvXParam.P) tildeTau_Q_involutive
    simpa [AlgHom.comp_apply] using congrArg (ratCastToWeylInvX K) h
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ratCastToWeylInvX_Z K,
               tildeTau_comm_ratCast]
    have h := congrArg (fun f => f WeylA2InvXParam.Z) tildeTau_Q_involutive
    simpa [AlgHom.comp_apply] using congrArg (ratCastToWeylInvX K) h

theorem tildeTau_fixes_Xhat :
    tildeTau K (WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.X)) =
    WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.X) := by
  simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_X, Xhat,
             embedInvX_ratCastToWeyl, tildeTau_comm_ratCast, tildeTau_Q_fixes_Xhat]

theorem tildeTau_fixes_Qhat :
    tildeTau K (WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.Q)) =
    WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.Q) := by
  simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Q, Qhat,
             embedInvX_ratCastToWeyl, tildeTau_comm_ratCast, tildeTau_Q_fixes_Qhat]

theorem tildeTau_fixes_Phat :
    tildeTau K (WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.P)) =
    WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.P) := by
  simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_P, Phat,
             embedInvX_ratCastToWeyl, tildeTau_comm_ratCast, tildeTau_Q_fixes_Phat]

theorem tildeTau_fixes_Zhat :
    tildeTau K (WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.Z)) =
    WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.Z) := by
  simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Z, Zhat,
             embedInvX_ratCastToWeyl, tildeTau_comm_ratCast, tildeTau_Q_fixes_Zhat]

/-- **Automatic Injectivity:** `dc2CounterexampleEnd K` is injective over every char-0 field `K`. -/
theorem dc2CounterexampleEnd_injective : Function.Injective (dc2CounterexampleEnd K) :=
  WeylA2Param.weylA2_hom_injective (dc2CounterexampleEnd K)

/-- **Non-Surjectivity:** `X` is outside the image of `dc2CounterexampleEnd K` over every char-0 field `K`. -/
theorem dc2CounterexampleEnd_not_surjective :
    (∀ a : WeylA2 K, dc2CounterexampleEnd K a ≠ WeylA2Param.X) ∧
    ¬ Function.Surjective (dc2CounterexampleEnd K) :=
  not_surjective_of_localized_involution (dc2CounterexampleEnd K) (tildeTau K)
    (tildeTau_fixes_Xhat K) (tildeTau_fixes_Qhat K) (tildeTau_fixes_Phat K) (tildeTau_fixes_Zhat K)
    (tildeTau_X K)

/-- **UNCONDITIONAL DISPROOF OF THE SECOND WEYL ALGEBRA DIXMIER CONJECTURE `DC₂(K)`:**
    For EVERY field `K` of characteristic `0`, there exists a `K`-algebra endomorphism
    `φ : A₂(K) →ₐ[K] A₂(K)` that is NOT surjective (and hence NOT an automorphism). -/
theorem not_dixmier_conjecture_2 : ¬ DixmierConjecture2 K := by
  intro hdc2
  exact (dc2CounterexampleEnd_not_surjective K).2 (hdc2 (dc2CounterexampleEnd K))

/-- **Non-Birationality in Every Ore Skew-Field Extension `Frac(A₂(K))`:**
    In any division ring `D` over `K` containing `A₂(K)[x⁻¹]` via `j` (`j X ≠ 0`) with an
    extension `τD` of `tildeTau K` (`τD (j u) = j (tildeTau K u)`), the image of
    `dc2CounterexampleEnd K` generates a proper division subring strictly excluding `j X`. -/
theorem dc2CounterexampleEnd_not_skewField_surjective
    {D : Type*} [DivisionRing D] [Algebra K D]
    (j : WeylA2InvX K →ₐ[K] D) (τD : D →ₐ[K] D)
    (hjX : j WeylA2InvXParam.X ≠ 0)
    (hext : ∀ u : WeylA2InvX K, τD (j u) = j (tildeTau K u)) :
    (∀ u ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D),
      u⁻¹ ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    (∀ a : WeylA2 K,
      j (WeylA2Param.embedInvX (dc2CounterexampleEnd K a)) ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    j WeylA2InvXParam.X ∉ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
  apply skewField_not_surjective_of_involution (dc2CounterexampleEnd K) j τD hjX
  · rw [hext, tildeTau_X, map_neg]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hext, tildeTau_fixes_Xhat]
    · rw [hext, tildeTau_fixes_Qhat]
    · rw [hext, tildeTau_fixes_Phat]
    · rw [hext, tildeTau_fixes_Zhat]

/-- **All-Orders Formal-`ħ` Non-Surjectivity:**
    `dc2CounterexampleEndFormal K : A₂(K[ħ]) →ₐ[K[ħ]] A₂(K[ħ])` is NOT surjective either,
    because its `ħ = 1` specialization is `dc2CounterexampleEnd K`. -/
theorem dc2CounterexampleEndFormal_not_surjective :
    ¬ Function.Surjective (dc2CounterexampleEndFormal K) := by
  have hcomm : ∀ A : WeylA2Formal K,
      evalFormalAtOneK K (dc2CounterexampleEndFormal K A) =
      dc2CounterexampleEnd K (evalFormalAtOneK K A) := by
    intro A
    have hX : evalFormalAtOneK K (dc2CounterexampleEndFormal K WeylA2Param.X) =
        dc2CounterexampleEnd K (evalFormalAtOneK K WeylA2Param.X) := by
      have h1 : evalFormalAtOneK K (WeylA2Param.X : WeylA2Formal K) = WeylA2Param.X := by
        simp [evalFormalAtOneK, WeylA2Param.X]
      rw [h1, dc2CounterexampleEndFormal, WeylA2Param.liftWeylA2Param_X,
          dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_X,
          XhatFormal, evalFormalAtOneK_ratCast, Xhat, Xhat_Q, Xhat_hbar, FormalQuadOp.toWeyl_Q]
    have hQ : evalFormalAtOneK K (dc2CounterexampleEndFormal K WeylA2Param.Q) =
        dc2CounterexampleEnd K (evalFormalAtOneK K WeylA2Param.Q) := by
      have h1 : evalFormalAtOneK K (WeylA2Param.Q : WeylA2Formal K) = WeylA2Param.Q := by
        simp [evalFormalAtOneK, WeylA2Param.Q]
      rw [h1, dc2CounterexampleEndFormal, WeylA2Param.liftWeylA2Param_Q,
          dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Q,
          QhatFormal, evalFormalAtOneK_ratCast, Qhat, Qhat_Q, Qhat_hbar, FormalQuadOp.toWeyl_Q]
    have hP : evalFormalAtOneK K (dc2CounterexampleEndFormal K WeylA2Param.P) =
        dc2CounterexampleEnd K (evalFormalAtOneK K WeylA2Param.P) := by
      have h1 : evalFormalAtOneK K (WeylA2Param.P : WeylA2Formal K) = WeylA2Param.P := by
        simp [evalFormalAtOneK, WeylA2Param.P]
      rw [h1, dc2CounterexampleEndFormal, WeylA2Param.liftWeylA2Param_P,
          dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_P,
          PhatFormal, evalFormalAtOneK_ratCast, Phat, Phat_Q, Phat_hbar, FormalQuadOp.toWeyl_Q]
    have hZ : evalFormalAtOneK K (dc2CounterexampleEndFormal K WeylA2Param.Z) =
        dc2CounterexampleEnd K (evalFormalAtOneK K WeylA2Param.Z) := by
      have h1 : evalFormalAtOneK K (WeylA2Param.Z : WeylA2Formal K) = WeylA2Param.Z := by
        simp [evalFormalAtOneK, WeylA2Param.Z]
      rw [h1, dc2CounterexampleEndFormal, WeylA2Param.liftWeylA2Param_Z,
          dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Z,
          ZhatFormal, evalFormalAtOneK_ratCast, Zhat, Zhat_Q, Zhat_hbar, FormalQuadOp.toWeyl_Q]
    have hscal : ∀ p : Polynomial K,
        evalFormalAtOneK K (dc2CounterexampleEndFormal K (algebraMap (Polynomial K) (WeylA2Formal K) p)) =
        dc2CounterexampleEnd K (evalFormalAtOneK K (algebraMap (Polynomial K) (WeylA2Formal K) p)) := fun p => by
      rw [AlgHom.commutes]
      have h1 : evalFormalAtOneK K (algebraMap (Polynomial K) (WeylA2Formal K) p) =
          algebraMap K (WeylA2 K) (p.eval (1 : K)) := by
        change WeylA2Param.mapBaseHom (Polynomial.evalRingHom (1 : K)) _
          (WeylA2Param.single PolyMonom4.one p) = WeylA2Param.single PolyMonom4.one (p.eval (1 : K))
        exact WeylA2Param.mapBaseHom_single _ _ _ _
      rw [h1, AlgHom.commutes]
    rw [WeylA2Param.eq_sum_single A]
    unfold Finsupp.sum
    simp only [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [WeylA2Param.single_eq_gen_prod]
    simp only [map_mul, map_pow, hscal, hX, hQ, hP, hZ]
  intro hsurj
  rcases hsurj WeylA2Param.X with ⟨A, hA⟩
  have h1 := congrArg (evalFormalAtOneK K) hA
  rw [hcomm] at h1
  have hX1 : evalFormalAtOneK K (WeylA2Param.X : WeylA2Formal K) = WeylA2Param.X := by
    simp [evalFormalAtOneK, WeylA2Param.X]
  rw [hX1] at h1
  exact (dc2CounterexampleEnd_not_surjective K).1 (evalFormalAtOneK K A) h1

end

end BaseChangeAndDC2

/-! ### Section 2: Exact Structural Support Certificates `(324, 463, 707, 538)`, `deg_{p,z} = (2,2,2,2)`, `deg_tot = (27,29,32,30)` -/

section StructuralCertificates

/-- Exact pointwise addition of univariate integer coefficient lists. -/
def upolyAdd : UPoly → UPoly → UPoly
  | [], v => v
  | u, [] => u
  | a :: as, b :: bs => (a + b) :: upolyAdd as bs

/-- Exact pointwise addition of bivariate integer coefficient tables. -/
def bpolyAdd : BPoly → BPoly → BPoly
  | [], q => q
  | p, [] => p
  | r :: rs, s :: ss => upolyAdd r s :: bpolyAdd rs ss

/-- Coefficient lookup in a `UPoly`. -/
def upolyCoeff : UPoly → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, b + 1 => upolyCoeff as b

/-- Coefficient lookup in a `BPoly`. -/
def bpolyCoeff : BPoly → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | r :: _, 0, b => upolyCoeff r b
  | _ :: rs, a + 1, b => bpolyCoeff rs a b

/-- Enumerate nonzero `(a, b)` indices of a `BPoly` in strictly ascending lexicographic order. -/
def upolySupportAux (a b : ℕ) : UPoly → List (ℕ × ℕ)
  | [] => []
  | c :: cs =>
      let rest := upolySupportAux a (b + 1) cs
      if c == 0 then rest else (a, b) :: rest

def bpolySupportAux (a : ℕ) : BPoly → List (ℕ × ℕ)
  | [] => []
  | r :: rs => upolySupportAux a 0 r ++ bpolySupportAux (a + 1) rs

def bpolySupportList (p : BPoly) : List (ℕ × ℕ) := bpolySupportAux 0 p

/-- Exact PBW support list of a `FormalQuadOp` at `ħ = 1` (assuming `D ≠ 0`). -/
def FormalQuadOp.supportList (op : FormalQuadOp) : List PolyMonom4 :=
  let s20 := (bpolySupportList op.c20).map fun p => ⟨p.1, p.2, 2, 0⟩
  let s11 := (bpolySupportList op.c11).map fun p => ⟨p.1, p.2, 1, 1⟩
  let s02 := (bpolySupportList op.c02).map fun p => ⟨p.1, p.2, 0, 2⟩
  let s10 := (bpolySupportList (bpolyAdd op.c10_0 op.c10_1)).map fun p => ⟨p.1, p.2, 1, 0⟩
  let s01 := (bpolySupportList (bpolyAdd op.c01_0 op.c01_1)).map fun p => ⟨p.1, p.2, 0, 1⟩
  let s00 := (bpolySupportList (bpolyAdd (bpolyAdd op.c00_0 op.c00_1) op.c00_2)).map fun p => ⟨p.1, p.2, 0, 0⟩
  s20 ++ s11 ++ s02 ++ s10 ++ s01 ++ s00

/-- Fast row-by-row nonzero count on `UPoly`/`BPoly` (recursion depth ≤ 30). -/
def upolyCount : UPoly → ℕ
  | [] => 0
  | c :: cs => (if c == 0 then 0 else 1) + upolyCount cs

def bpolyCount : BPoly → ℕ
  | [] => 0
  | r :: rs => upolyCount r + bpolyCount rs

/-- Fast row-by-row maximum `a + b` over nonzero entries `(a, b)` of `UPoly`/`BPoly` (depth ≤ 30). -/
def upolyMaxSum (a b : ℕ) : UPoly → ℕ
  | [] => 0
  | c :: cs => max (if c == 0 then 0 else a + b) (upolyMaxSum a (b + 1) cs)

def bpolyMaxSum (a : ℕ) : BPoly → ℕ
  | [] => 0
  | r :: rs => max (upolyMaxSum a 0 r) (bpolyMaxSum (a + 1) rs)

def FormalQuadOp.termCount (op : FormalQuadOp) : ℕ :=
  bpolyCount op.c20 + bpolyCount op.c11 + bpolyCount op.c02 +
  bpolyCount (bpolyAdd op.c10_0 op.c10_1) + bpolyCount (bpolyAdd op.c01_0 op.c01_1) +
  bpolyCount (bpolyAdd (bpolyAdd op.c00_0 op.c00_1) op.c00_2)

def FormalQuadOp.maxMomDeg (op : FormalQuadOp) : ℕ :=
  max (if bpolyCount op.c20 == 0 then 0 else 2)
  (max (if bpolyCount op.c11 == 0 then 0 else 2)
  (max (if bpolyCount op.c02 == 0 then 0 else 2)
  (max (if bpolyCount (bpolyAdd op.c10_0 op.c10_1) == 0 then 0 else 1)
       (if bpolyCount (bpolyAdd op.c01_0 op.c01_1) == 0 then 0 else 1))))

def FormalQuadOp.maxTotalDeg (op : FormalQuadOp) : ℕ :=
  let s10 := bpolyAdd op.c10_0 op.c10_1
  let s01 := bpolyAdd op.c01_0 op.c01_1
  let s00 := bpolyAdd (bpolyAdd op.c00_0 op.c00_1) op.c00_2
  max (if bpolyCount op.c20 == 0 then 0 else bpolyMaxSum 0 op.c20 + 2)
  (max (if bpolyCount op.c11 == 0 then 0 else bpolyMaxSum 0 op.c11 + 2)
  (max (if bpolyCount op.c02 == 0 then 0 else bpolyMaxSum 0 op.c02 + 2)
  (max (if bpolyCount s10 == 0 then 0 else bpolyMaxSum 0 s10 + 1)
  (max (if bpolyCount s01 == 0 then 0 else bpolyMaxSum 0 s01 + 1)
       (if bpolyCount s00 == 0 then 0 else bpolyMaxSum 0 s00)))))

lemma upolyToMv_add : ∀ u v : UPoly, upolyToMv (upolyAdd u v) = upolyToMv u + upolyToMv v
  | [], v => by simp [upolyAdd, upolyToMv]
  | a :: as, [] => by simp [upolyAdd, upolyToMv]
  | a :: as, b :: bs => by
      simp only [upolyAdd, upolyToMv, map_add, upolyToMv_add as bs]
      ring

lemma bpolyToMv_add : ∀ p q : BPoly, bpolyToMv (bpolyAdd p q) = bpolyToMv p + bpolyToMv q
  | [], q => by simp [bpolyAdd, bpolyToMv]
  | r :: rs, [] => by simp [bpolyAdd, bpolyToMv]
  | r :: rs, s :: ss => by
      simp only [bpolyAdd, bpolyToMv, upolyToMv_add, bpolyToMv_add rs ss]
      ring

lemma coeff_upolyToMv : ∀ (u : UPoly) (m : Fin 2 →₀ ℕ),
    (upolyToMv u).coeff m = if m 0 = 0 then upolyCoeff u (m 1) else 0
  | [], m => by simp [upolyToMv, upolyCoeff, AddMonoidAlgebra.coeff_zero]
  | a :: as, m => by
      simp only [upolyToMv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C]
      have hX1 : (MvPolynomial.X 1 * upolyToMv as).coeff m =
          if m 1 = 0 then 0 else (upolyToMv as).coeff (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) := by
        rw [mul_comm, MvPolynomial.coeff_mul_X']
        by_cases h1 : m 1 = 0
        · rw [ite_eq_left h1, ite_eq_right (by simp [Finsupp.mem_support_iff, h1])]
        · rw [ite_eq_right h1, ite_eq_left (Finsupp.mem_support_iff.mpr h1)]
      rw [hX1]
      by_cases hm0 : m 0 = 0
      · rw [ite_eq_left hm0]
        by_cases hm1 : m 1 = 0
        · have hmzero : m = 0 := by ext i; fin_cases i <;> simp [hm0, hm1]
          simp [hmzero, upolyCoeff]
        · have hmne : m ≠ 0 := by intro h; rw [h] at hm1; simp at hm1
          rw [ite_eq_right hmne.symm, zero_add, ite_eq_right hm1, coeff_upolyToMv as]
          have hsub0 : (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 := by simp [hm0]
          have hsub1 : (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = m 1 - 1 := by simp
          rw [ite_eq_left hsub0, hsub1]
          cases h : m 1 with
          | zero => exact absurd h hm1
          | succ k => simp [upolyCoeff]
      · rw [ite_eq_right hm0]
        have hmne : m ≠ 0 := by intro h; rw [h] at hm0; simp at hm0
        rw [ite_eq_right hmne.symm, zero_add]
        split_ifs with hm1
        · rfl
        · rw [coeff_upolyToMv as]
          have hsub0 : (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 ≠ 0 := by simp [hm0]
          rw [ite_eq_right hsub0]

lemma coeff_bpolyToMv : ∀ (p : BPoly) (m : Fin 2 →₀ ℕ),
    (bpolyToMv p).coeff m = bpolyCoeff p (m 0) (m 1)
  | [], m => by simp [bpolyToMv, bpolyCoeff, AddMonoidAlgebra.coeff_zero]
  | r :: rs, m => by
      simp only [bpolyToMv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_upolyToMv]
      have hX0 : (MvPolynomial.X 0 * bpolyToMv rs).coeff m =
          if m 0 = 0 then 0 else (bpolyToMv rs).coeff (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) := by
        rw [mul_comm, MvPolynomial.coeff_mul_X']
        by_cases h0 : m 0 = 0
        · rw [ite_eq_left h0, ite_eq_right (by simp [Finsupp.mem_support_iff, h0])]
        · rw [ite_eq_right h0, ite_eq_left (Finsupp.mem_support_iff.mpr h0)]
      rw [hX0]
      cases h : m 0 with
      | zero => simp [bpolyCoeff]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, bpolyCoeff, coeff_bpolyToMv rs]
        have hsub0 : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = k := by simp [h]
        have hsub1 : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = m 1 := by simp
        rw [hsub0, hsub1]

lemma mem_upolySupportAux : ∀ (a b : ℕ) (u : UPoly) (x : ℕ × ℕ),
    x ∈ upolySupportAux a b u ↔ x.1 = a ∧ b ≤ x.2 ∧ upolyCoeff u (x.2 - b) ≠ 0
  | a, b, [], x => by simp [upolySupportAux, upolyCoeff]
  | a, b, c :: cs, x => by
      unfold upolySupportAux
      dsimp only
      by_cases hc : c = 0
      · simp only [hc, beq_self_eq_true, ↓reduceIte, mem_upolySupportAux a (b + 1) cs]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, by omega, ?_⟩
          have hsub : x.2 - b = (x.2 - (b + 1)) + 1 := by omega
          rw [hsub]; exact h3
        · rintro ⟨h1, h2, h3⟩
          have hne : x.2 ≠ b := by intro heq; subst heq; simp [upolyCoeff] at h3
          refine ⟨h1, by omega, ?_⟩
          have hsub : x.2 - b = (x.2 - (b + 1)) + 1 := by omega
          rw [hsub] at h3; exact h3
      · simp only [beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
                   mem_upolySupportAux a (b + 1) cs]
        constructor
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · simp [upolyCoeff, hc]
          · refine ⟨h1, by omega, ?_⟩
            have hsub : x.2 - b = (x.2 - (b + 1)) + 1 := by omega
            rw [hsub]; exact h3
        · rintro ⟨h1, h2, h3⟩
          by_cases heq : x.2 = b
          · left; exact Prod.ext h1 heq
          · right; refine ⟨h1, by omega, ?_⟩
            have hsub : x.2 - b = (x.2 - (b + 1)) + 1 := by omega
            rw [hsub] at h3; exact h3

lemma nodup_upolySupportAux : ∀ (a b : ℕ) (u : UPoly), (upolySupportAux a b u).Nodup
  | _, _, [] => List.nodup_nil
  | a, b, c :: cs => by
      unfold upolySupportAux
      dsimp only
      split_ifs
      · exact nodup_upolySupportAux a (b + 1) cs
      · rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, nodup_upolySupportAux a (b + 1) cs⟩
        have := (mem_upolySupportAux a (b + 1) cs (a, b)).mp hmem
        omega

lemma mem_bpolySupportAux : ∀ (a : ℕ) (p : BPoly) (x : ℕ × ℕ),
    x ∈ bpolySupportAux a p ↔ a ≤ x.1 ∧ bpolyCoeff p (x.1 - a) x.2 ≠ 0
  | a, [], x => by simp [bpolySupportAux, bpolyCoeff]
  | a, r :: rs, x => by
      simp only [bpolySupportAux, List.mem_append, mem_upolySupportAux, mem_bpolySupportAux (a + 1) rs]
      constructor
      · rintro (⟨h1, _, h3⟩ | ⟨h1, h2⟩)
        · subst h1; simpa [bpolyCoeff] using h3
        · refine ⟨by omega, ?_⟩
          have hsub : x.1 - a = (x.1 - (a + 1)) + 1 := by omega
          rw [hsub]; exact h2
      · rintro ⟨h1, h2⟩
        by_cases heq : x.1 = a
        · left; subst heq; simp [bpolyCoeff] at h2; exact ⟨rfl, Nat.zero_le _, h2⟩
        · right; refine ⟨by omega, ?_⟩
          have hsub : x.1 - a = (x.1 - (a + 1)) + 1 := by omega
          rw [hsub] at h2; exact h2

lemma nodup_bpolySupportAux : ∀ (a : ℕ) (p : BPoly), (bpolySupportAux a p).Nodup
  | _, [] => List.nodup_nil
  | a, r :: rs => by
      unfold bpolySupportAux
      rw [List.nodup_append]
      refine ⟨nodup_upolySupportAux a 0 r, nodup_bpolySupportAux (a + 1) rs, ?_⟩
      intro x hx1 y hy2 hxy
      subst hxy
      have h1 := ((mem_upolySupportAux a 0 r x).mp hx1).1
      have h2 := ((mem_bpolySupportAux (a + 1) rs x).mp hy2).1
      omega

lemma mem_bpolySupportList (p : BPoly) (x : ℕ × ℕ) :
    x ∈ bpolySupportList p ↔ bpolyCoeff p x.1 x.2 ≠ 0 := by
  simpa [bpolySupportList] using mem_bpolySupportAux 0 p x

lemma nodup_bpolySupportList (p : BPoly) : (bpolySupportList p).Nodup :=
  nodup_bpolySupportAux 0 p

lemma nodup_FormalQuadOp_supportList (op : FormalQuadOp) : op.supportList.Nodup := by
  unfold FormalQuadOp.supportList
  have hmap : ∀ (p : BPoly) (c d : ℕ),
      ((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).Nodup := fun p c d => by
    apply List.Nodup.map _ (nodup_bpolySupportList p)
    intro x y h; simp only [PolyMonom4.mk.injEq] at h; exact Prod.ext h.1 h.2.1
  have hdisj : ∀ (l₁ l₂ : List PolyMonom4),
      (∀ m ∈ l₁, ∀ n ∈ l₂, m ≠ n) → l₁.Nodup → l₂.Nodup → (l₁ ++ l₂).Nodup := fun l₁ l₂ hd h1 h2 =>
    List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hd a ha b hb hab⟩
  refine hdisj _ _ ?_ (hdisj _ _ ?_ (hdisj _ _ ?_ (hdisj _ _ ?_ (hdisj _ _ ?_
    (hmap _ 2 0) (hmap _ 1 1)) (hmap _ 0 2)) (hmap _ 1 0)) (hmap _ 0 1)) (hmap _ 0 0)
  · intro m hm n hn h; subst h; simp only [List.mem_append, List.mem_map] at hm hn
    rcases hn with ⟨_, _, rfl⟩
    rcases hm with ((((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;>
      simp [PolyMonom4.mk.injEq] at h
  · intro m hm n hn h; subst h; simp only [List.mem_append, List.mem_map] at hm hn
    rcases hn with ⟨_, _, rfl⟩
    rcases hm with (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;>
      simp [PolyMonom4.mk.injEq] at h
  · intro m hm n hn h; subst h; simp only [List.mem_append, List.mem_map] at hm hn
    rcases hn with ⟨_, _, rfl⟩
    rcases hm with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;>
      simp [PolyMonom4.mk.injEq] at h
  · intro m hm n hn h; subst h; simp only [List.mem_append, List.mem_map] at hm hn
    rcases hn with ⟨_, _, rfl⟩
    rcases hm with (⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
      simp [PolyMonom4.mk.injEq] at h
  · intro m hm n hn h; subst h; simp only [List.mem_map] at hm hn
    rcases hn with ⟨_, _, rfl⟩; rcases hm with ⟨_, _, h⟩; simp [PolyMonom4.mk.injEq] at h

noncomputable section

private lemma coeff_mvToWeyl_mul_monom_Q (f : MvPolynomial (Fin 2) ℤ) (c d : ℕ) (m : PolyMonom4) :
    (castWeylIntToQ 1 (mvToWeyl 1 f) *
      WeylA2Param.single ⟨0, 0, c, d⟩ (1 : ℚ)).coeff m =
    if m.cp = c ∧ m.dz = d then
      ((f.coeff (Finsupp.single 0 m.ax + Finsupp.single 1 m.bq) : ℤ) : ℚ)
    else 0 := by
  have hsingle_mul : ∀ (u : Fin 2 →₀ ℕ) (r : ℤ),
      WeylA2Param.single (ħ := (1 : ℚ)) ⟨u 0, u 1, 0, 0⟩ (r : ℚ) *
        WeylA2Param.single ⟨0, 0, c, d⟩ (1 : ℚ) =
      WeylA2Param.single ⟨u 0, u 1, c, d⟩ (r : ℚ) := fun u r => by
    apply WeylA2Param.embedInvX_injective
    rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
        WeylA2Param.embedInvX_single, WeylA2InvXParam.single_mul_single]
    unfold WeylA2InvXParam.mulMonom
    simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
          WeylA2InvXParam.smul_single]
  have hcast_mv : castWeylIntToQ 1 (mvToWeyl 1 f) =
      ∑ u ∈ f.support, WeylA2Param.single (ħ := (1 : ℚ)) ⟨u 0, u 1, 0, 0⟩ ((f.coeff u : ℤ) : ℚ) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change WeylA2Param.mapBaseHom (Int.castRingHom ℚ) _
      ((MvPolynomial.monomial u (f.coeff u)).coeff.sum fun v r => WeylA2Param.single ⟨v 0, v 1, 0, 0⟩ r) = _
    rw [MvPolynomial.sum_monomial_eq (by simp), WeylA2Param.mapBaseHom_single]
    rfl
  rw [hcast_mv, Finset.sum_mul, WeylA2Param.coeff_sum]
  have hterm : ∀ u ∈ f.support,
      (WeylA2Param.single (ħ := (1 : ℚ)) ⟨u 0, u 1, 0, 0⟩ ((f.coeff u : ℤ) : ℚ) *
        WeylA2Param.single ⟨0, 0, c, d⟩ 1).coeff m =
      if ⟨u 0, u 1, c, d⟩ = m then ((f.coeff u : ℤ) : ℚ) else 0 := fun u _ => by
    rw [hsingle_mul, WeylA2Param.coeff_single]
  rw [Finset.sum_congr rfl hterm]
  set u0 : Fin 2 →₀ ℕ := Finsupp.single 0 m.ax + Finsupp.single 1 m.bq
  by_cases hcd : m.cp = c ∧ m.dz = d
  · rw [ite_eq_left hcd]
    by_cases hu0 : u0 ∈ f.support
    · rw [Finset.sum_eq_single u0]
      · have heq : (⟨u0 0, u0 1, c, d⟩ : PolyMonom4) = m := by
          ext <;> simp [u0, hcd.1, hcd.2]
        rw [ite_eq_left heq]
      · intro u _ hne
        rw [ite_eq_right]
        intro heq; apply hne
        have hax : u 0 = m.ax := congrArg PolyMonom4.ax heq
        have hbq : u 1 = m.bq := congrArg PolyMonom4.bq heq
        ext i; fin_cases i <;> simp [u0, hax, hbq]
      · intro h; exact absurd hu0 h
    · have h0 : f.coeff u0 = 0 := MvPolynomial.notMem_support_iff.mp hu0
      rw [h0, Int.cast_zero]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [ite_eq_right]
      intro heq; apply hu0
      have hueq : u = u0 := by
        have hax : u 0 = m.ax := congrArg PolyMonom4.ax heq
        have hbq : u 1 = m.bq := congrArg PolyMonom4.bq heq
        ext i; fin_cases i <;> simp [u0, hax, hbq]
      rwa [← hueq]
  · rw [ite_eq_right hcd]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [ite_eq_right]
    intro heq; apply hcd
    exact ⟨(congrArg PolyMonom4.cp heq).symm, (congrArg PolyMonom4.dz heq).symm⟩

private lemma P_mul_P_eq : (WeylA2Param.P : WeylA2 ℚ) * WeylA2Param.P = WeylA2Param.single ⟨0, 0, 2, 0⟩ 1 := by
  apply WeylA2Param.embedInvX_injective
  rw [map_mul, WeylA2Param.embedInvX_P, WeylA2Param.embedInvX_single,
      WeylA2InvXParam.P, WeylA2InvXParam.single_mul_single]
  unfold WeylA2InvXParam.mulMonom
  simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
        Finset.sum_range_succ]

private lemma P_mul_Z_eq : (WeylA2Param.P : WeylA2 ℚ) * WeylA2Param.Z = WeylA2Param.single ⟨0, 0, 1, 1⟩ 1 := by
  apply WeylA2Param.embedInvX_injective
  rw [map_mul, WeylA2Param.embedInvX_P, WeylA2Param.embedInvX_Z, WeylA2Param.embedInvX_single,
      WeylA2InvXParam.P, WeylA2InvXParam.Z, WeylA2InvXParam.single_mul_single]
  unfold WeylA2InvXParam.mulMonom
  simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
        Finset.sum_range_succ]

private lemma Z_mul_Z_eq : (WeylA2Param.Z : WeylA2 ℚ) * WeylA2Param.Z = WeylA2Param.single ⟨0, 0, 0, 2⟩ 1 := by
  apply WeylA2Param.embedInvX_injective
  rw [map_mul, WeylA2Param.embedInvX_Z, WeylA2Param.embedInvX_single,
      WeylA2InvXParam.Z, WeylA2InvXParam.single_mul_single]
  unfold WeylA2InvXParam.mulMonom
  simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
        Finset.sum_range_succ]

private lemma alg_mul_eq_smul_Q (c : ℚ) (A : WeylA2 ℚ) :
    algebraMap ℚ (WeylA2 ℚ) c * A = c • A := (Algebra.smul_def c A).symm

/-- Exact PBW coefficient formula for `FormalQuadOp.toWeyl_Q D op`. -/
lemma coeff_toWeyl_Q (D : ℤ) (op : FormalQuadOp) (m : PolyMonom4) :
    (op.toWeyl_Q D).coeff m =
    ((1 : ℚ) / (D : ℚ)) * (
      (if m.cp = 2 ∧ m.dz = 0 then (bpolyCoeff op.c20 m.ax m.bq : ℚ) else 0) +
      (if m.cp = 1 ∧ m.dz = 1 then (bpolyCoeff op.c11 m.ax m.bq : ℚ) else 0) +
      (if m.cp = 0 ∧ m.dz = 2 then (bpolyCoeff op.c02 m.ax m.bq : ℚ) else 0) +
      (if m.cp = 1 ∧ m.dz = 0 then (bpolyCoeff (bpolyAdd op.c10_0 op.c10_1) m.ax m.bq : ℚ) else 0) +
      (if m.cp = 0 ∧ m.dz = 1 then (bpolyCoeff (bpolyAdd op.c01_0 op.c01_1) m.ax m.bq : ℚ) else 0) +
      (if m.cp = 0 ∧ m.dz = 0 then
        (bpolyCoeff (bpolyAdd (bpolyAdd op.c00_0 op.c00_1) op.c00_2) m.ax m.bq : ℚ) else 0)) := by
  unfold FormalQuadOp.toWeyl_Q
  have hev1 : evalFormalAt (1 : ℚ) (op.toWeylFormal_Q D) =
      algebraMap ℚ (WeylA2 ℚ) ((1 : ℚ) / (D : ℚ)) * castWeylIntToQ 1 ((op.toMv 1).toWeyl 1) :=
    FormalQuadOp.evalFormalAt_toWeylFormal_Q D 1 op
  rw [hev1, alg_mul_eq_smul_Q, WeylA2Param.coeff_smul]
  apply congrArg (((1 : ℚ) / (D : ℚ)) * ·)
  unfold MvQuadOp.toWeyl FormalQuadOp.toMv
  have hP : castWeylIntToQ 1 WeylA2Param.P = WeylA2Param.single ⟨0, 0, 1, 0⟩ (1 : ℚ) := by
    simp [castWeylIntToQ, WeylA2Param.P]
  have hZ : castWeylIntToQ 1 WeylA2Param.Z = WeylA2Param.single ⟨0, 0, 0, 1⟩ (1 : ℚ) := by
    simp [castWeylIntToQ, WeylA2Param.Z]
  have hP2 : castWeylIntToQ 1 (WeylA2Param.P * WeylA2Param.P) = WeylA2Param.single ⟨0, 0, 2, 0⟩ (1 : ℚ) := by
    rw [map_mul, hP]; exact P_mul_P_eq
  have hPZ : castWeylIntToQ 1 (WeylA2Param.P * WeylA2Param.Z) = WeylA2Param.single ⟨0, 0, 1, 1⟩ (1 : ℚ) := by
    rw [map_mul, hP, hZ]; exact P_mul_Z_eq
  have hZ2 : castWeylIntToQ 1 (WeylA2Param.Z * WeylA2Param.Z) = WeylA2Param.single ⟨0, 0, 0, 2⟩ (1 : ℚ) := by
    rw [map_mul, hZ]; exact Z_mul_Z_eq
  have h10 : bpolyToMv op.c10_0 + MvPolynomial.C (1 : ℤ) * bpolyToMv op.c10_1 =
      bpolyToMv (bpolyAdd op.c10_0 op.c10_1) := by simp [bpolyToMv_add]
  have h01 : bpolyToMv op.c01_0 + MvPolynomial.C (1 : ℤ) * bpolyToMv op.c01_1 =
      bpolyToMv (bpolyAdd op.c01_0 op.c01_1) := by simp [bpolyToMv_add]
  have h00 : bpolyToMv op.c00_0 + MvPolynomial.C (1 : ℤ) * bpolyToMv op.c00_1 +
      MvPolynomial.C ((1 : ℤ) * 1) * bpolyToMv op.c00_2 =
      bpolyToMv (bpolyAdd (bpolyAdd op.c00_0 op.c00_1) op.c00_2) := by simp [bpolyToMv_add]
  rw [h10, h01, h00]
  have hm00 : castWeylIntToQ 1 (mvToWeyl 1 (bpolyToMv (bpolyAdd (bpolyAdd op.c00_0 op.c00_1) op.c00_2))) =
      castWeylIntToQ 1 (mvToWeyl 1 (bpolyToMv (bpolyAdd (bpolyAdd op.c00_0 op.c00_1) op.c00_2))) *
      WeylA2Param.single ⟨0, 0, 0, 0⟩ (1 : ℚ) := (mul_one _).symm
  simp only [map_add, map_mul, hP2, hPZ, hZ2, hP, hZ, WeylA2Param.coeff_add]
  rw [hm00]
  simp only [coeff_mvToWeyl_mul_monom_Q, coeff_bpolyToMv]
  simp

/-- The PBW support of `op.toWeyl_Q D` equals `op.supportList.toFinset` for any `D ≠ 0`. -/
theorem support_toWeyl_Q_eq {D : ℤ} (hD : (D : ℚ) ≠ 0) (op : FormalQuadOp) :
    (op.toWeyl_Q D).toFinsupp.support = op.supportList.toFinset := by
  ext m
  rw [Finsupp.mem_support_iff, List.mem_toFinset]
  change (op.toWeyl_Q D).coeff m ≠ 0 ↔ m ∈ op.supportList
  rw [coeff_toWeyl_Q]
  have hinvD : (1 : ℚ) / (D : ℚ) ≠ 0 := one_div_ne_zero hD
  rw [mul_ne_zero_iff, and_iff_right hinvD]
  unfold FormalQuadOp.supportList
  simp only [List.mem_append, List.mem_map, mem_bpolySupportList]
  rcases m with ⟨a, b, c, d⟩
  -- Case split on `(c, d)`!
  by_cases h20 : c = 2 ∧ d = 0
  · rcases h20 with ⟨rfl, rfl⟩
    constructor
    · intro h; left; left; left; left; left; exact ⟨(a, b), by simpa using h, rfl⟩
    · rintro (((((⟨⟨a', b'⟩, h, heq⟩ | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩)
      · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩; simpa using h
      all_goals simp [PolyMonom4.mk.injEq] at heq
  · by_cases h11 : c = 1 ∧ d = 1
    · rcases h11 with ⟨rfl, rfl⟩
      constructor
      · intro h; left; left; left; left; right; exact ⟨(a, b), by simpa using h, rfl⟩
      · rintro (((((⟨_, _, heq⟩ | ⟨⟨a', b'⟩, h, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩)
        · simp [PolyMonom4.mk.injEq] at heq
        · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩; simpa using h
        all_goals simp [PolyMonom4.mk.injEq] at heq
    · by_cases h02 : c = 0 ∧ d = 2
      · rcases h02 with ⟨rfl, rfl⟩
        constructor
        · intro h; left; left; left; right; exact ⟨(a, b), by simpa using h, rfl⟩
        · rintro (((((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | ⟨⟨a', b'⟩, h, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩)
          · simp [PolyMonom4.mk.injEq] at heq
          · simp [PolyMonom4.mk.injEq] at heq
          · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩; simpa using h
          all_goals simp [PolyMonom4.mk.injEq] at heq
      · by_cases h10 : c = 1 ∧ d = 0
        · rcases h10 with ⟨rfl, rfl⟩
          constructor
          · intro h; left; left; right; exact ⟨(a, b), by simpa using h, rfl⟩
          · rintro (((((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨⟨a', b'⟩, h, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩)
            · simp [PolyMonom4.mk.injEq] at heq
            · simp [PolyMonom4.mk.injEq] at heq
            · simp [PolyMonom4.mk.injEq] at heq
            · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩; simpa using h
            all_goals simp [PolyMonom4.mk.injEq] at heq
        · by_cases h01 : c = 0 ∧ d = 1
          · rcases h01 with ⟨rfl, rfl⟩
            constructor
            · intro h; left; right; exact ⟨(a, b), by simpa using h, rfl⟩
            · rintro (((((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨⟨a', b'⟩, h, heq⟩) | ⟨_, _, heq⟩)
              · simp [PolyMonom4.mk.injEq] at heq
              · simp [PolyMonom4.mk.injEq] at heq
              · simp [PolyMonom4.mk.injEq] at heq
              · simp [PolyMonom4.mk.injEq] at heq
              · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩; simpa using h
              · simp [PolyMonom4.mk.injEq] at heq
          · by_cases h00 : c = 0 ∧ d = 0
            · rcases h00 with ⟨rfl, rfl⟩
              constructor
              · intro h; right; exact ⟨(a, b), by simpa using h, rfl⟩
              · rintro (((((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨⟨a', b'⟩, h, heq⟩)
                · simp [PolyMonom4.mk.injEq] at heq
                · simp [PolyMonom4.mk.injEq] at heq
                · simp [PolyMonom4.mk.injEq] at heq
                · simp [PolyMonom4.mk.injEq] at heq
                · simp [PolyMonom4.mk.injEq] at heq
                · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩; simpa using h
            · simp only [ite_eq_right h20, ite_eq_right h11, ite_eq_right h02, ite_eq_right h10, ite_eq_right h01, ite_eq_right h00,
                         add_zero, ne_eq, not_true_eq_false, false_iff]
              rintro (((((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;>
                simp only [PolyMonom4.mk.injEq] at h
              · exact h20 ⟨h.2.2.1.symm, h.2.2.2.symm⟩
              · exact h11 ⟨h.2.2.1.symm, h.2.2.2.symm⟩
              · exact h02 ⟨h.2.2.1.symm, h.2.2.2.symm⟩
              · exact h10 ⟨h.2.2.1.symm, h.2.2.2.symm⟩
              · exact h01 ⟨h.2.2.1.symm, h.2.2.2.symm⟩
              · exact h00 ⟨h.2.2.1.symm, h.2.2.2.symm⟩

lemma support_ratCastToWeyl_eq (K : Type*) [Field K] [CharZero K] (A : WeylA2 ℚ) :
    (ratCastToWeyl K A).toFinsupp.support = A.toFinsupp.support := by
  ext m
  simp only [Finsupp.mem_support_iff]
  change (Rat.castHom K) (A.toFinsupp m) ≠ 0 ↔ A.toFinsupp m ≠ 0
  rw [map_ne_zero_iff _ (RingHom.injective (Rat.castHom K))]

private lemma upolySupportAux_length : ∀ (a b : ℕ) (u : UPoly),
    (upolySupportAux a b u).length = upolyCount u
  | _, _, [] => rfl
  | a, b, c :: cs => by
      unfold upolySupportAux upolyCount
      dsimp only
      split_ifs <;> simp [upolySupportAux_length a (b + 1) cs, add_comm]

private lemma bpolySupportAux_length : ∀ (a : ℕ) (p : BPoly),
    (bpolySupportAux a p).length = bpolyCount p
  | _, [] => rfl
  | a, r :: rs => by
      simp [bpolySupportAux, bpolyCount, upolySupportAux_length, bpolySupportAux_length (a + 1) rs]

private lemma upolySupportAux_sup_sum : ∀ (a b : ℕ) (u : UPoly),
    (upolySupportAux a b u).toFinset.sup (fun x => x.1 + x.2) = upolyMaxSum a b u
  | _, _, [] => by simp [upolySupportAux, upolyMaxSum]
  | a, b, c :: cs => by
      unfold upolySupportAux upolyMaxSum
      dsimp only
      split_ifs
      · simp [upolySupportAux_sup_sum a (b + 1) cs]
      · simp [List.toFinset_cons, Finset.sup_insert, upolySupportAux_sup_sum a (b + 1) cs]

private lemma bpolySupportAux_sup_sum : ∀ (a : ℕ) (p : BPoly),
    (bpolySupportAux a p).toFinset.sup (fun x => x.1 + x.2) = bpolyMaxSum a p
  | _, [] => by simp [bpolySupportAux, bpolyMaxSum]
  | a, r :: rs => by
      simp [bpolySupportAux, bpolyMaxSum, List.toFinset_append, Finset.sup_union,
            upolySupportAux_sup_sum, bpolySupportAux_sup_sum (a + 1) rs]

private lemma sup_momDeg_map_bpoly (p : BPoly) (c d : ℕ) :
    (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).toFinset).sup
      PolyMonom4.momDeg = if bpolyCount p == 0 then 0 else c + d := by
  have hlen : (bpolySupportList p).length = bpolyCount p := bpolySupportAux_length 0 p
  cases h : bpolyCount p with
  | zero =>
    have hnil : bpolySupportList p = [] := List.eq_nil_of_length_eq_zero (hlen.trans h)
    simp [hnil]
  | succ k =>
    have hne : (bpolySupportList p).toFinset.Nonempty := by
      cases hl : bpolySupportList p with
      | nil => rw [hl] at hlen; simp [h] at hlen
      | cons x xs => exact ⟨x, by simp⟩
    have hsup : (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).toFinset).sup
        PolyMonom4.momDeg = c + d := by
      apply le_antisymm
      · refine Finset.sup_le fun m hm => ?_
        rw [List.mem_toFinset, List.mem_map] at hm
        rcases hm with ⟨_, _, rfl⟩
        exact le_rfl
      · rcases hne with ⟨x, hx⟩
        rw [List.mem_toFinset] at hx
        have hmem : (⟨x.1, x.2, c, d⟩ : PolyMonom4) ∈
            ((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).toFinset := by
          rw [List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩
        exact Finset.le_sup (f := PolyMonom4.momDeg) hmem
    simpa [Nat.succ_ne_zero] using hsup

private lemma sup_totalDeg_map_bpoly (p : BPoly) (c d : ℕ) :
    (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).toFinset).sup
      PolyMonom4.totalDeg = if bpolyCount p == 0 then 0 else bpolyMaxSum 0 p + (c + d) := by
  have hlen : (bpolySupportList p).length = bpolyCount p := bpolySupportAux_length 0 p
  have hbase : (bpolySupportList p).toFinset.sup (fun x => x.1 + x.2) = bpolyMaxSum 0 p :=
    bpolySupportAux_sup_sum 0 p
  cases h : bpolyCount p with
  | zero =>
    have hnil : bpolySupportList p = [] := List.eq_nil_of_length_eq_zero (hlen.trans h)
    simp [hnil]
  | succ k =>
    have hne : (bpolySupportList p).toFinset.Nonempty := by
      cases hl : bpolySupportList p with
      | nil => rw [hl] at hlen; simp [h] at hlen
      | cons x xs => exact ⟨x, by simp⟩
    have hsup : (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).toFinset).sup
        PolyMonom4.totalDeg = bpolyMaxSum 0 p + (c + d) := by
      apply le_antisymm
      · refine Finset.sup_le fun m hm => ?_
        rw [List.mem_toFinset, List.mem_map] at hm
        rcases hm with ⟨x, hx, rfl⟩
        have hle : x.1 + x.2 ≤ bpolyMaxSum 0 p := by
          rw [← hbase]; exact Finset.le_sup (f := fun y : ℕ × ℕ => y.1 + y.2) (List.mem_toFinset.mpr hx)
        dsimp only [PolyMonom4.totalDeg]; omega
      · rw [← hbase]
        have hle2 : ∀ x ∈ (bpolySupportList p).toFinset,
            x.1 + x.2 + (c + d) ≤
              (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).toFinset).sup
                PolyMonom4.totalDeg := fun x hx => by
          have hmem : (⟨x.1, x.2, c, d⟩ : PolyMonom4) ∈
              ((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).toFinset := by
            rw [List.mem_toFinset, List.mem_map]; exact ⟨x, List.mem_toFinset.mp hx, rfl⟩
          have h1 := Finset.le_sup (f := PolyMonom4.totalDeg) hmem
          dsimp only [PolyMonom4.totalDeg] at h1; omega
        have hsup_le : (bpolySupportList p).toFinset.sup (fun x => x.1 + x.2) ≤
            (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).toFinset).sup
              PolyMonom4.totalDeg - (c + d) := by
          refine Finset.sup_le fun x hx => ?_
          have := hle2 x hx; omega
        rcases hne with ⟨x, hx⟩
        have hx0 := hle2 x hx
        omega
    simpa [Nat.succ_ne_zero] using hsup

lemma card_support_toWeyl_Q {D : ℤ} (hD : (D : ℚ) ≠ 0) (op : FormalQuadOp) :
    (op.toWeyl_Q D).toFinsupp.support.card = op.termCount := by
  rw [support_toWeyl_Q_eq hD op, List.toFinset_card_of_nodup (nodup_FormalQuadOp_supportList op)]
  unfold FormalQuadOp.supportList FormalQuadOp.termCount
  simp only [List.length_append, List.length_map, bpolySupportList, bpolySupportAux_length]

lemma sup_momDeg_toWeyl_Q {D : ℤ} (hD : (D : ℚ) ≠ 0) (op : FormalQuadOp) :
    (op.toWeyl_Q D).toFinsupp.support.sup PolyMonom4.momDeg = op.maxMomDeg := by
  rw [support_toWeyl_Q_eq hD op]
  unfold FormalQuadOp.supportList FormalQuadOp.maxMomDeg
  simp only [List.toFinset_append, Finset.sup_union, sup_momDeg_map_bpoly]
  have h00 : (if bpolyCount (bpolyAdd (bpolyAdd op.c00_0 op.c00_1) op.c00_2) == 0 then 0 else 0 + 0) = 0 := by
    split_ifs <;> rfl
  rw [h00]
  simp only [Nat.max_zero, Nat.add_zero, Nat.zero_add, max_assoc]

lemma sup_totalDeg_toWeyl_Q {D : ℤ} (hD : (D : ℚ) ≠ 0) (op : FormalQuadOp) :
    (op.toWeyl_Q D).toFinsupp.support.sup PolyMonom4.totalDeg = op.maxTotalDeg := by
  rw [support_toWeyl_Q_eq hD op]
  unfold FormalQuadOp.supportList FormalQuadOp.maxTotalDeg
  dsimp only
  simp only [List.toFinset_append, Finset.sup_union, sup_totalDeg_map_bpoly]
  simp only [Nat.add_zero, Nat.zero_add, max_assoc]

private lemma Xhat_termCount_eq : Xhat_fop.termCount = 324 := by rfl
private lemma Qhat_termCount_eq : Qhat_fop.termCount = 463 := by rfl
private lemma Phat_termCount_eq : Phat_fop.termCount = 707 := by rfl
private lemma Zhat_termCount_eq : Zhat_fop.termCount = 538 := by rfl

private lemma Xhat_maxMomDeg_eq : Xhat_fop.maxMomDeg = 2 := by rfl
private lemma Qhat_maxMomDeg_eq : Qhat_fop.maxMomDeg = 2 := by rfl
private lemma Phat_maxMomDeg_eq : Phat_fop.maxMomDeg = 2 := by rfl
private lemma Zhat_maxMomDeg_eq : Zhat_fop.maxMomDeg = 2 := by rfl

private lemma Xhat_maxTotalDeg_eq : Xhat_fop.maxTotalDeg = 27 := by rfl
private lemma Qhat_maxTotalDeg_eq : Qhat_fop.maxTotalDeg = 29 := by rfl
private lemma Phat_maxTotalDeg_eq : Phat_fop.maxTotalDeg = 32 := by rfl
private lemma Zhat_maxTotalDeg_eq : Zhat_fop.maxTotalDeg = 30 := by rfl

private lemma D_X_ne_zero' : (D_X : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
private lemma D_Q_ne_zero' : (D_Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
private lemma D_P_ne_zero' : (D_P : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
private lemma D_Z_ne_zero' : (D_Z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)

/-- **Exact PBW Term Counts over Every Char-0 Field `K`:** `(324, 463, 707, 538)`, sum `= 2,032`. -/
theorem dc2CounterexampleEnd_termCounts (K : Type*) [Field K] [CharZero K] :
    (dc2CounterexampleEnd K WeylA2Param.X).toFinsupp.support.card = 324 ∧
    (dc2CounterexampleEnd K WeylA2Param.Q).toFinsupp.support.card = 463 ∧
    (dc2CounterexampleEnd K WeylA2Param.P).toFinsupp.support.card = 707 ∧
    (dc2CounterexampleEnd K WeylA2Param.Z).toFinsupp.support.card = 538 ∧
    (dc2CounterexampleEnd K WeylA2Param.X).toFinsupp.support.card +
      (dc2CounterexampleEnd K WeylA2Param.Q).toFinsupp.support.card +
      (dc2CounterexampleEnd K WeylA2Param.P).toFinsupp.support.card +
      (dc2CounterexampleEnd K WeylA2Param.Z).toFinsupp.support.card = 2032 := by
  have hX : (dc2CounterexampleEnd K WeylA2Param.X).toFinsupp.support.card = 324 := by
    simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_X, Xhat,
               support_ratCastToWeyl_eq, Xhat_Q, card_support_toWeyl_Q D_X_ne_zero', Xhat_termCount_eq]
  have hQ : (dc2CounterexampleEnd K WeylA2Param.Q).toFinsupp.support.card = 463 := by
    simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Q, Qhat,
               support_ratCastToWeyl_eq, Qhat_Q, card_support_toWeyl_Q D_Q_ne_zero', Qhat_termCount_eq]
  have hP : (dc2CounterexampleEnd K WeylA2Param.P).toFinsupp.support.card = 707 := by
    simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_P, Phat,
               support_ratCastToWeyl_eq, Phat_Q, card_support_toWeyl_Q D_P_ne_zero', Phat_termCount_eq]
  have hZ : (dc2CounterexampleEnd K WeylA2Param.Z).toFinsupp.support.card = 538 := by
    simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Z, Zhat,
               support_ratCastToWeyl_eq, Zhat_Q, card_support_toWeyl_Q D_Z_ne_zero', Zhat_termCount_eq]
  exact ⟨hX, hQ, hP, hZ, by omega⟩

/-- **Exact Minimal Quadratic Momentum Degrees over Every Char-0 Field `K`:** `deg_{p,z} = (2, 2, 2, 2)`. -/
theorem dc2CounterexampleEnd_momentumDegrees (K : Type*) [Field K] [CharZero K] :
    (dc2CounterexampleEnd K WeylA2Param.X).toFinsupp.support.sup PolyMonom4.momDeg = 2 ∧
    (dc2CounterexampleEnd K WeylA2Param.Q).toFinsupp.support.sup PolyMonom4.momDeg = 2 ∧
    (dc2CounterexampleEnd K WeylA2Param.P).toFinsupp.support.sup PolyMonom4.momDeg = 2 ∧
    (dc2CounterexampleEnd K WeylA2Param.Z).toFinsupp.support.sup PolyMonom4.momDeg = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_X, Xhat,
               support_ratCastToWeyl_eq, Xhat_Q, sup_momDeg_toWeyl_Q D_X_ne_zero', Xhat_maxMomDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Q, Qhat,
               support_ratCastToWeyl_eq, Qhat_Q, sup_momDeg_toWeyl_Q D_Q_ne_zero', Qhat_maxMomDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_P, Phat,
               support_ratCastToWeyl_eq, Phat_Q, sup_momDeg_toWeyl_Q D_P_ne_zero', Phat_maxMomDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Z, Zhat,
               support_ratCastToWeyl_eq, Zhat_Q, sup_momDeg_toWeyl_Q D_Z_ne_zero', Zhat_maxMomDeg_eq]

/-- **Exact Total PBW Degrees over Every Char-0 Field `K`:** `(27, 29, 32, 30)` (max `32`). -/
theorem dc2CounterexampleEnd_totalDegrees (K : Type*) [Field K] [CharZero K] :
    (dc2CounterexampleEnd K WeylA2Param.X).toFinsupp.support.sup PolyMonom4.totalDeg = 27 ∧
    (dc2CounterexampleEnd K WeylA2Param.Q).toFinsupp.support.sup PolyMonom4.totalDeg = 29 ∧
    (dc2CounterexampleEnd K WeylA2Param.P).toFinsupp.support.sup PolyMonom4.totalDeg = 32 ∧
    (dc2CounterexampleEnd K WeylA2Param.Z).toFinsupp.support.sup PolyMonom4.totalDeg = 30 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_X, Xhat,
               support_ratCastToWeyl_eq, Xhat_Q, sup_totalDeg_toWeyl_Q D_X_ne_zero', Xhat_maxTotalDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Q, Qhat,
               support_ratCastToWeyl_eq, Qhat_Q, sup_totalDeg_toWeyl_Q D_Q_ne_zero', Qhat_maxTotalDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_P, Phat,
               support_ratCastToWeyl_eq, Phat_Q, sup_totalDeg_toWeyl_Q D_P_ne_zero', Phat_maxTotalDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Z, Zhat,
               support_ratCastToWeyl_eq, Zhat_Q, sup_totalDeg_toWeyl_Q D_Z_ne_zero', Zhat_maxTotalDeg_eq]

end

end StructuralCertificates

/-! ### Section 3: Classical Limit `PC₂(K)` & `JC₄(K)` Refutation Over Every Char-0 Field `K` -/

section ClassicalLimitPC2JC4

noncomputable section

/-- Formal partial derivative on `MvPolynomial (Fin 4) R` (`0=x, 1=q, 2=p, 3=z`). -/
def mvDeriv4 {R : Type*} [CommRing R] (i : Fin 4) (P : MvPolynomial (Fin 4) R) :
    MvPolynomial (Fin 4) R :=
  P.coeff.sum fun m c =>
    if m i = 0 then 0 else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : R) * c)

lemma mvDeriv4_zero {R : Type*} [CommRing R] (i : Fin 4) :
    mvDeriv4 i (0 : MvPolynomial (Fin 4) R) = 0 := by simp [mvDeriv4, AddMonoidAlgebra.coeff_zero]

lemma mvDeriv4_add {R : Type*} [CommRing R] (i : Fin 4) (P Q : MvPolynomial (Fin 4) R) :
    mvDeriv4 i (P + Q) = mvDeriv4 i P + mvDeriv4 i Q := by
  unfold mvDeriv4
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun m a b => ?_)
  split_ifs <;> simp [mul_add, map_add]

lemma mvDeriv4_sum {R : Type*} [CommRing R] {ι : Type*} (i : Fin 4) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4) R) :
    mvDeriv4 i (∑ j ∈ s, f j) = ∑ j ∈ s, mvDeriv4 i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvDeriv4_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, mvDeriv4_add, ih]

lemma mvDeriv4_monomial {R : Type*} [CommRing R] (i : Fin 4) (m : Fin 4 →₀ ℕ) (c : R) :
    mvDeriv4 i (MvPolynomial.monomial m c) =
    if m i = 0 then 0 else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : R) * c) := by
  unfold mvDeriv4
  rw [MvPolynomial.sum_monomial_eq (by simp)]

lemma mvDeriv4_C {R : Type*} [CommRing R] (i : Fin 4) (c : R) :
    mvDeriv4 i (MvPolynomial.C c) = 0 := by
  change mvDeriv4 i (MvPolynomial.monomial 0 c) = 0
  rw [mvDeriv4_monomial]; simp

lemma mvDeriv4_C_mul {R : Type*} [CommRing R] (i : Fin 4) (c : R) (P : MvPolynomial (Fin 4) R) :
    mvDeriv4 i (MvPolynomial.C c * P) = MvPolynomial.C c * mvDeriv4 i P := by
  rw [MvPolynomial.as_sum P, Finset.mul_sum, mvDeriv4_sum, mvDeriv4_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.C_mul_monomial, mvDeriv4_monomial, mvDeriv4_monomial]
  split_ifs
  · simp
  · rw [MvPolynomial.C_mul_monomial]; congr 1; ring

lemma mvDeriv4_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin 4)
    (P : MvPolynomial (Fin 4) R) :
    mvDeriv4 i (MvPolynomial.map f P) = MvPolynomial.map f (mvDeriv4 i P) := by
  rw [MvPolynomial.as_sum P, map_sum, mvDeriv4_sum, mvDeriv4_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, mvDeriv4_monomial, mvDeriv4_monomial]
  split_ifs
  · simp
  · rw [MvPolynomial.map_monomial, map_mul f, map_natCast f]

lemma mvDeriv4_X {R : Type*} [CommRing R] (i j : Fin 4) :
    mvDeriv4 i (MvPolynomial.X j : MvPolynomial (Fin 4) R) = if i = j then 1 else 0 := by
  change mvDeriv4 i (MvPolynomial.monomial (Finsupp.single j 1) (1 : R)) = _
  rw [mvDeriv4_monomial]
  by_cases hij : i = j
  · subst hij; simp
  · have : (Finsupp.single j (1 : ℕ)) i = 0 := by simp [Ne.symm hij]
    simp [this, hij]

lemma mvDeriv4_mul {R : Type*} [CommRing R] (i : Fin 4) (P Q : MvPolynomial (Fin 4) R) :
    mvDeriv4 i (P * Q) = mvDeriv4 i P * Q + P * mvDeriv4 i Q := by
  have hmon : ∀ (m₁ m₂ : Fin 4 →₀ ℕ) (c₁ c₂ : R),
      mvDeriv4 i (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂) =
      mvDeriv4 i (MvPolynomial.monomial m₁ c₁) * MvPolynomial.monomial m₂ c₂ +
      MvPolynomial.monomial m₁ c₁ * mvDeriv4 i (MvPolynomial.monomial m₂ c₂) := fun m₁ m₂ c₁ c₂ => by
    rw [MvPolynomial.monomial_mul_monomial, mvDeriv4_monomial, mvDeriv4_monomial, mvDeriv4_monomial]
    by_cases h1 : m₁ i = 0 <;> by_cases h2 : m₂ i = 0
    · simp [h1, h2]
    · have hsub : m₁ + m₂ - Finsupp.single i 1 = m₁ + (m₂ - Finsupp.single i 1) := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, h1]; omega
        · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
                     ite_eq_right (Ne.symm hk), tsub_zero]
      simp only [h1, h2, ↓reduceIte, zero_mul, zero_add, MvPolynomial.monomial_mul_monomial,
                 Finsupp.add_apply, hsub]
      congr 1; ring
    · have hsub : m₁ + m₂ - Finsupp.single i 1 = (m₁ - Finsupp.single i 1) + m₂ := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, h2]; omega
        · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
                     ite_eq_right (Ne.symm hk), tsub_zero]
      simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, MvPolynomial.monomial_mul_monomial,
                 Finsupp.add_apply, hsub]
      congr 1; ring
    · have h12 : m₁ i + m₂ i ≠ 0 := by omega
      have hsub1 : m₁ + m₂ - Finsupp.single i 1 = (m₁ - Finsupp.single i 1) + m₂ := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
                     ite_eq_right (Ne.symm hk), tsub_zero]
      have hsub2 : m₁ + m₂ - Finsupp.single i 1 = m₁ + (m₂ - Finsupp.single i 1) := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
                     ite_eq_right (Ne.symm hk), tsub_zero]
      simp only [Finsupp.add_apply, h1, h2, h12, ↓reduceIte, MvPolynomial.monomial_mul_monomial, ← hsub1, ← hsub2,
                 ← map_add, Nat.cast_add]
      congr 1; ring
  rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
  rw [Finset.sum_mul, mvDeriv4_sum, mvDeriv4_sum, mvDeriv4_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum, mvDeriv4_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₂ _ => hmon m₁ m₂ _ _

/-- Canonical 4D Poisson bracket `{F, G} = (∂_p F ∂_x G - ∂_x F ∂_p G) + (∂_z F ∂_q G - ∂_q F ∂_z G)`
    with `{p, x} = 1` and `{z, q} = 1`. -/
def poissonBracket {R : Type*} [CommRing R] (F G : MvPolynomial (Fin 4) R) :
    MvPolynomial (Fin 4) R :=
  (mvDeriv4 2 F * mvDeriv4 0 G - mvDeriv4 0 F * mvDeriv4 2 G) +
  (mvDeriv4 3 F * mvDeriv4 1 G - mvDeriv4 1 F * mvDeriv4 3 G)

lemma poissonBracket_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F G : MvPolynomial (Fin 4) R) :
    poissonBracket (MvPolynomial.map f F) (MvPolynomial.map f G) =
    MvPolynomial.map f (poissonBracket F G) := by
  simp only [poissonBracket, mvDeriv4_map, map_add, map_sub, map_mul]

lemma poissonBracket_self {R : Type*} [CommRing R] (F : MvPolynomial (Fin 4) R) :
    poissonBracket F F = 0 := by
  unfold poissonBracket; ring

lemma poissonBracket_antisymm {R : Type*} [CommRing R] (F G : MvPolynomial (Fin 4) R) :
    poissonBracket F G = -poissonBracket G F := by
  unfold poissonBracket; ring

/-- 4-variable monomial exponent associated to a `PolyMonom4`. -/
def polyMonom4ToExp (m : PolyMonom4) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 m.ax + Finsupp.single 1 m.bq + Finsupp.single 2 m.cp + Finsupp.single 3 m.dz

lemma polyMonom4ToExp_apply (m : PolyMonom4) :
    polyMonom4ToExp m 0 = m.ax ∧ polyMonom4ToExp m 1 = m.bq ∧
    polyMonom4ToExp m 2 = m.cp ∧ polyMonom4ToExp m 3 = m.dz := by
  unfold polyMonom4ToExp
  refine ⟨by simp, by simp, by simp, by simp⟩

lemma polyMonom4ToExp_add (m₁ m₂ : PolyMonom4) :
    polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 0 0) = polyMonom4ToExp m₁ + polyMonom4ToExp m₂ := by
  ext i; fin_cases i <;> simp [PolyMonom4.shift, polyMonom4ToExp]

/-- Extract the `ħ^k` coefficient of a formal-`ħ` operator as a classical polynomial in `ℚ[x, q, p, z]`. -/
def weylFormalCoeffAt (k : ℕ) (A : WeylA2Formal ℚ) : MvPolynomial (Fin 4) ℚ :=
  A.toFinsupp.sum fun m p => MvPolynomial.monomial (polyMonom4ToExp m) (p.coeff k)

lemma weylFormalCoeffAt_zero (k : ℕ) : weylFormalCoeffAt k 0 = 0 := by
  simp [weylFormalCoeffAt]

lemma weylFormalCoeffAt_add (k : ℕ) (A B : WeylA2Formal ℚ) :
    weylFormalCoeffAt k (A + B) = weylFormalCoeffAt k A + weylFormalCoeffAt k B := by
  unfold weylFormalCoeffAt
  change (A.toFinsupp + B.toFinsupp).sum _ = _
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun m p q => ?_)
  rw [Polynomial.coeff_add, map_add]

lemma weylFormalCoeffAt_sub (k : ℕ) (A B : WeylA2Formal ℚ) :
    weylFormalCoeffAt k (A - B) = weylFormalCoeffAt k A - weylFormalCoeffAt k B := by
  have h := weylFormalCoeffAt_add k (A - B) B
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma weylFormalCoeffAt_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → WeylA2Formal ℚ) :
    weylFormalCoeffAt k (∑ i ∈ s, f i) = ∑ i ∈ s, weylFormalCoeffAt k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weylFormalCoeffAt_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, weylFormalCoeffAt_add, ih]

lemma weylFormalCoeffAt_single (k : ℕ) (m : PolyMonom4) (p : Polynomial ℚ) :
    weylFormalCoeffAt k (WeylA2Param.single m p) =
    MvPolynomial.monomial (polyMonom4ToExp m) (p.coeff k) := by
  unfold weylFormalCoeffAt
  rw [WeylA2Param.toFinsupp_single, Finsupp.sum_single_index (by simp)]

private lemma poly_coeff_mul_zero (p q : Polynomial ℚ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} from by decide]
  simp

private lemma poly_coeff_mul_one (p q : Polynomial ℚ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from by decide]
  simp

/-- **Exact Semiclassical Limit Theorem:**
    For ANY `A, B ∈ A₂(ℚ[ħ])`, the `ħ¹`-coefficient of `[A, B]` equals the canonical
    Poisson bracket `{A₀, B₀}` of their `ħ = 0` classical limits! -/
theorem coeff1_comm_eq_poissonBracket (A B : WeylA2Formal ℚ) :
    weylFormalCoeffAt 1 (A * B - B * A) =
    poissonBracket (weylFormalCoeffAt 0 A) (weylFormalCoeffAt 0 B) := by
  -- Helper for a single-monomial product `single m₁ p₁ * single m₂ p₂`
  have hsingle_prod : ∀ (m₁ m₂ : PolyMonom4) (p₁ p₂ : Polynomial ℚ),
      weylFormalCoeffAt 1 (WeylA2Param.single (ħ := Polynomial.X) m₁ p₁ * WeylA2Param.single m₂ p₂) =
      MvPolynomial.monomial (polyMonom4ToExp m₁ + polyMonom4ToExp m₂)
        (p₁.coeff 0 * p₂.coeff 1 + p₁.coeff 1 * p₂.coeff 0) +
      mvDeriv4 2 (MvPolynomial.monomial (polyMonom4ToExp m₁) (p₁.coeff 0)) *
        mvDeriv4 0 (MvPolynomial.monomial (polyMonom4ToExp m₂) (p₂.coeff 0)) +
      mvDeriv4 3 (MvPolynomial.monomial (polyMonom4ToExp m₁) (p₁.coeff 0)) *
        mvDeriv4 1 (MvPolynomial.monomial (polyMonom4ToExp m₂) (p₂.coeff 0)) := fun m₁ m₂ p₁ p₂ => by
    have hmul : WeylA2Param.single (ħ := Polynomial.X) m₁ p₁ * WeylA2Param.single m₂ p₂ =
        (p₁ * p₂) • WeylA2Param.mulMonom Polynomial.X m₁ m₂ := by
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, map_smul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2InvXParam.single_mul_single]
      congr 1
      unfold WeylA2Param.mulMonom WeylA2InvXParam.mulMonom
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hle : j ≤ m₂.ax ∧ l ≤ m₂.bq
      · rw [WeylA2Param.embedInvX_single]; congr 1
        unfold PolyMonom4.toMonom4 PolyMonom4.shift Monom4.shift
        simp only [Monom4.mk.injEq, and_true]; omega
      · push Not at hle
        have hz : WeylA2InvXParam.pbwCoeff m₁.toMonom4 m₂.toMonom4 j l = 0 := by
          unfold WeylA2InvXParam.pbwCoeff PolyMonom4.toMonom4
          by_cases hj : j ≤ m₂.ax
          · rw [fallingFact_nat_eq_zero_of_lt m₂.bq l (hle hj)]; simp
          · rw [fallingFact_nat_eq_zero_of_lt m₂.ax j (by omega)]; simp
        have hz' : WeylA2Param.pbwCoeff m₁ m₂ j l = 0 := hz
        simp [hz, hz']
    rw [hmul]
    unfold WeylA2Param.mulMonom
    rw [Finset.smul_sum, weylFormalCoeffAt_sum]
    have hinner : ∀ j ∈ Finset.range (m₁.cp + 1),
        weylFormalCoeffAt 1 ((p₁ * p₂) • ∑ l ∈ Finset.range (m₁.dz + 1),
          WeylA2Param.single (PolyMonom4.shift m₁ m₂ j l)
            ((WeylA2Param.pbwCoeff m₁ m₂ j l : Polynomial ℚ) * Polynomial.X ^ (j + l))) =
        ∑ l ∈ Finset.range (m₁.dz + 1),
          MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ j l))
            (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ j l : Polynomial ℚ) *
              Polynomial.X ^ (j + l))).coeff 1) := fun j _ => by
      rw [Finset.smul_sum, weylFormalCoeffAt_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [WeylA2Param.smul_single, weylFormalCoeffAt_single]
    rw [Finset.sum_congr rfl hinner]
    -- Collapse the double sum over `j, l`: only `(0,0)`, `(1,0)`, `(0,1)` can have `j + l ≤ 1`!
    have hcoeff_high : ∀ j l : ℕ, 1 < j + l →
        ((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ j l : Polynomial ℚ) *
          Polynomial.X ^ (j + l))).coeff 1 = 0 := fun j l hgt => by
      rw [mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ j l : Polynomial ℚ)), ← mul_assoc,
          Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X_pow']
      rw [ite_eq_right (by omega), zero_mul]
    have hcoeff_00 : ((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ 0 0 : Polynomial ℚ) *
        Polynomial.X ^ (0 + 0))).coeff 1 = p₁.coeff 0 * p₂.coeff 1 + p₁.coeff 1 * p₂.coeff 0 := by
      simp only [WeylA2Param.pbwCoeff, Nat.choose_zero_right, fallingFact, Nat.cast_one,
                 mul_one, Int.cast_one, add_zero, pow_zero, poly_coeff_mul_one]
    have hterm_0 : (∑ l ∈ Finset.range (m₁.dz + 1),
        MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 0 l))
          (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ 0 l : Polynomial ℚ) *
            Polynomial.X ^ (0 + l))).coeff 1)) =
        MvPolynomial.monomial (polyMonom4ToExp m₁ + polyMonom4ToExp m₂)
          (p₁.coeff 0 * p₂.coeff 1 + p₁.coeff 1 * p₂.coeff 0) +
        mvDeriv4 3 (MvPolynomial.monomial (polyMonom4ToExp m₁) (p₁.coeff 0)) *
          mvDeriv4 1 (MvPolynomial.monomial (polyMonom4ToExp m₂) (p₂.coeff 0)) := by
      rw [Finset.sum_range_succ']
      rw [hcoeff_00, polyMonom4ToExp_add, add_comm]
      apply congrArg (_ + ·)
      cases hdz : m₁.dz with
      | zero =>
        simp [mvDeriv4_monomial, (polyMonom4ToExp_apply m₁).2.2.2, hdz]
      | succ d' =>
        rw [Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range d',
            MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 0 (x + 1 + 1)))
              (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ 0 (x + 1 + 1) : Polynomial ℚ) *
                Polynomial.X ^ (0 + (x + 1 + 1)))).coeff 1) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [hcoeff_high 0 (x + 1 + 1) (by omega), map_zero]
        rw [hrest, zero_add, mvDeriv4_monomial, mvDeriv4_monomial]
        simp only [(polyMonom4ToExp_apply m₁).2.2.2, (polyMonom4ToExp_apply m₂).2.1, hdz,
                   Nat.succ_ne_zero, ↓reduceIte]
        by_cases hbq : m₂.bq = 0
        · simp [hbq, WeylA2Param.pbwCoeff, fallingFact, hdz]
        · rw [ite_eq_right hbq, MvPolynomial.monomial_mul_monomial, show (0 : ℕ) + 1 = 1 from rfl]
          have hexp : polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 0 1) =
              (polyMonom4ToExp m₁ - Finsupp.single 3 1) + (polyMonom4ToExp m₂ - Finsupp.single 1 1) := by
            ext i; fin_cases i <;>
              simp [PolyMonom4.shift, polyMonom4ToExp, hdz]
          rw [hexp]; congr 1
          rw [pow_one,
              mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ 0 1 : Polynomial ℚ)), ← mul_assoc,
              Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X, poly_coeff_mul_zero]
          simp only [WeylA2Param.pbwCoeff, Nat.choose_zero_right, Nat.choose_one_right,
                     fallingFact, hdz, Nat.cast_one, mul_one, one_mul, Int.cast_mul,
                     Int.cast_natCast]
          push_cast
          ring
    have hterm_1 : (∑ j ∈ Finset.range m₁.cp, ∑ l ∈ Finset.range (m₁.dz + 1),
        MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ (j + 1) l))
          (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ (j + 1) l : Polynomial ℚ) *
            Polynomial.X ^ (j + 1 + l))).coeff 1)) =
        mvDeriv4 2 (MvPolynomial.monomial (polyMonom4ToExp m₁) (p₁.coeff 0)) *
          mvDeriv4 0 (MvPolynomial.monomial (polyMonom4ToExp m₂) (p₂.coeff 0)) := by
      cases hcp : m₁.cp with
      | zero =>
        simp [mvDeriv4_monomial, (polyMonom4ToExp_apply m₁).2.2.1, hcp]
      | succ c' =>
        rw [Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range c', ∑ l ∈ Finset.range (m₁.dz + 1),
            MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ (x + 1 + 1) l))
              (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ (x + 1 + 1) l : Polynomial ℚ) *
                Polynomial.X ^ (x + 1 + 1 + l))).coeff 1) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun l _ => ?_
          rw [hcoeff_high (x + 1 + 1) l (by omega), map_zero]
        rw [hrest, zero_add, Finset.sum_range_succ']
        have hrest_l : ∑ x ∈ Finset.range m₁.dz,
            MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 1 (x + 1)))
              (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ 1 (x + 1) : Polynomial ℚ) *
                Polynomial.X ^ (1 + (x + 1)))).coeff 1) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [hcoeff_high 1 (x + 1) (by omega), map_zero]
        rw [hrest_l, zero_add, mvDeriv4_monomial, mvDeriv4_monomial]
        simp only [(polyMonom4ToExp_apply m₁).2.2.1, (polyMonom4ToExp_apply m₂).1, hcp,
                   Nat.succ_ne_zero, ↓reduceIte]
        by_cases hax : m₂.ax = 0
        · simp [hax, WeylA2Param.pbwCoeff, fallingFact, hcp]
        · rw [ite_eq_right hax, MvPolynomial.monomial_mul_monomial, show (0 : ℕ) + 1 = 1 from rfl]
          have hexp : polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 1 0) =
              (polyMonom4ToExp m₁ - Finsupp.single 2 1) + (polyMonom4ToExp m₂ - Finsupp.single 0 1) := by
            ext i; fin_cases i <;>
              simp [PolyMonom4.shift, polyMonom4ToExp, hcp]
          rw [hexp]; congr 1
          rw [pow_one,
              mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ 1 0 : Polynomial ℚ)), ← mul_assoc,
              Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X, poly_coeff_mul_zero]
          simp only [WeylA2Param.pbwCoeff, Nat.choose_zero_right, Nat.choose_one_right,
                     fallingFact, hcp, Nat.cast_one, mul_one, Int.cast_mul,
                     Int.cast_natCast]
          push_cast
          ring
    rw [Finset.sum_range_succ', hterm_0, hterm_1]
    ring
  -- Extend from single monomials to arbitrary `A, B` by bilinearity!
  rw [WeylA2Param.eq_sum_single A, WeylA2Param.eq_sum_single B]
  unfold Finsupp.sum
  rw [weylFormalCoeffAt_sub, Finset.sum_mul, Finset.sum_mul,
      weylFormalCoeffAt_sum, weylFormalCoeffAt_sum]
  have hL : ∀ m₁ ∈ A.toFinsupp.support,
      weylFormalCoeffAt 1 (WeylA2Param.single m₁ (A.toFinsupp m₁) *
        ∑ m₂ ∈ B.toFinsupp.support, WeylA2Param.single m₂ (B.toFinsupp m₂)) =
      ∑ m₂ ∈ B.toFinsupp.support,
        weylFormalCoeffAt 1 (WeylA2Param.single m₁ (A.toFinsupp m₁) *
          WeylA2Param.single m₂ (B.toFinsupp m₂)) := fun m₁ _ => by
    rw [Finset.mul_sum, weylFormalCoeffAt_sum]
  have hR : ∀ m₂ ∈ B.toFinsupp.support,
      weylFormalCoeffAt 1 (WeylA2Param.single m₂ (B.toFinsupp m₂) *
        ∑ m₁ ∈ A.toFinsupp.support, WeylA2Param.single m₁ (A.toFinsupp m₁)) =
      ∑ m₁ ∈ A.toFinsupp.support,
        weylFormalCoeffAt 1 (WeylA2Param.single m₂ (B.toFinsupp m₂) *
          WeylA2Param.single m₁ (A.toFinsupp m₁)) := fun m₂ _ => by
    rw [Finset.mul_sum, weylFormalCoeffAt_sum]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm (s := B.toFinsupp.support),
      ← Finset.sum_sub_distrib]
  have hA0 : weylFormalCoeffAt 0 (∑ m₁ ∈ A.toFinsupp.support, WeylA2Param.single m₁ (A.toFinsupp m₁)) =
      ∑ m₁ ∈ A.toFinsupp.support, MvPolynomial.monomial (polyMonom4ToExp m₁) ((A.toFinsupp m₁).coeff 0) := by
    rw [weylFormalCoeffAt_sum]
    exact Finset.sum_congr rfl fun m₁ _ => weylFormalCoeffAt_single 0 m₁ _
  have hB0 : weylFormalCoeffAt 0 (∑ m₂ ∈ B.toFinsupp.support, WeylA2Param.single m₂ (B.toFinsupp m₂)) =
      ∑ m₂ ∈ B.toFinsupp.support, MvPolynomial.monomial (polyMonom4ToExp m₂) ((B.toFinsupp m₂).coeff 0) := by
    rw [weylFormalCoeffAt_sum]
    exact Finset.sum_congr rfl fun m₂ _ => weylFormalCoeffAt_single 0 m₂ _
  rw [hA0, hB0]
  unfold poissonBracket
  simp only [mvDeriv4_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [hsingle_prod m₁ m₂, hsingle_prod m₂ m₁, add_comm (polyMonom4ToExp m₂) (polyMonom4ToExp m₁)]
  have hsym : (A.toFinsupp m₁).coeff 0 * (B.toFinsupp m₂).coeff 1 +
      (A.toFinsupp m₁).coeff 1 * (B.toFinsupp m₂).coeff 0 =
      (B.toFinsupp m₂).coeff 0 * (A.toFinsupp m₁).coeff 1 +
      (B.toFinsupp m₂).coeff 1 * (A.toFinsupp m₁).coeff 0 := by ring
  rw [hsym]; ring

/-- The classical limit polynomial map `Φ_cl : Fin 4 → MvPolynomial (Fin 4) K` over any char-0 field `K`. -/
def Xcl_Q : MvPolynomial (Fin 4) ℚ := weylFormalCoeffAt 0 Xhat_hbar
def Qcl_Q : MvPolynomial (Fin 4) ℚ := weylFormalCoeffAt 0 Qhat_hbar
def Pcl_Q : MvPolynomial (Fin 4) ℚ := weylFormalCoeffAt 0 Phat_hbar
def Zcl_Q : MvPolynomial (Fin 4) ℚ := weylFormalCoeffAt 0 Zhat_hbar

def classicalMap_Q : Fin 4 → MvPolynomial (Fin 4) ℚ := ![Xcl_Q, Qcl_Q, Pcl_Q, Zcl_Q]

def classicalMap (K : Type*) [Field K] [CharZero K] : Fin 4 → MvPolynomial (Fin 4) K :=
  fun i => MvPolynomial.map (Rat.castHom K) (classicalMap_Q i)

/-- **All 6 Canonical Classical Poisson Brackets over `ℚ`** (immediate from `WeylA2Formal ℚ`!). -/
theorem classical_poisson_brackets_Q :
    poissonBracket Pcl_Q Xcl_Q = 1 ∧
    poissonBracket Zcl_Q Qcl_Q = 1 ∧
    poissonBracket Xcl_Q Qcl_Q = 0 ∧
    poissonBracket Pcl_Q Zcl_Q = 0 ∧
    poissonBracket Pcl_Q Qcl_Q = 0 ∧
    poissonBracket Zcl_Q Xcl_Q = 0 := by
  have hX1 : weylFormalCoeffAt 1 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X) = 1 := by
    change weylFormalCoeffAt 1 (WeylA2Param.single PolyMonom4.one Polynomial.X) = 1
    rw [weylFormalCoeffAt_single]
    have h0 : polyMonom4ToExp PolyMonom4.one = 0 := by ext i; fin_cases i <;> simp [polyMonom4ToExp, PolyMonom4.one]
    simp [h0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Pcl_Q, Xcl_Q, ← coeff1_comm_eq_poissonBracket, bracket_Phat_Xhat_hbar, hX1]
  · rw [Zcl_Q, Qcl_Q, ← coeff1_comm_eq_poissonBracket, bracket_Zhat_Qhat_hbar, hX1]
  · rw [Xcl_Q, Qcl_Q, ← coeff1_comm_eq_poissonBracket, comm_Xhat_Qhat_hbar, sub_self, weylFormalCoeffAt_zero]
  · rw [Pcl_Q, Zcl_Q, ← coeff1_comm_eq_poissonBracket, comm_Phat_Zhat_hbar, sub_self, weylFormalCoeffAt_zero]
  · rw [Pcl_Q, Qcl_Q, ← coeff1_comm_eq_poissonBracket, comm_Phat_Qhat_hbar, sub_self, weylFormalCoeffAt_zero]
  · rw [Zcl_Q, Xcl_Q, ← coeff1_comm_eq_poissonBracket, comm_Zhat_Xhat_hbar, sub_self, weylFormalCoeffAt_zero]

/-- **All 6 Canonical Classical Poisson Brackets over Every Char-0 Field `K`.** -/
theorem classical_poisson_brackets (K : Type*) [Field K] [CharZero K] :
    poissonBracket (classicalMap K 2) (classicalMap K 0) = 1 ∧
    poissonBracket (classicalMap K 3) (classicalMap K 1) = 1 ∧
    poissonBracket (classicalMap K 0) (classicalMap K 1) = 0 ∧
    poissonBracket (classicalMap K 2) (classicalMap K 3) = 0 ∧
    poissonBracket (classicalMap K 2) (classicalMap K 1) = 0 ∧
    poissonBracket (classicalMap K 3) (classicalMap K 0) = 0 := by
  rcases classical_poisson_brackets_Q with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [classicalMap, classicalMap_Q, Matrix.cons_val_zero, Matrix.cons_val_one,
               Matrix.cons_val, poissonBracket_map]
  · rw [h1, map_one]
  · rw [h2, map_one]
  · rw [h3, map_zero]
  · rw [h4, map_zero]
  · rw [h5, map_zero]
  · rw [h6, map_zero]

/-- 4×4 Jacobian matrix of a polynomial map `F : Fin 4 → MvPolynomial (Fin 4) R`. -/
def jacMatrix {R : Type*} [CommRing R] (F : Fin 4 → MvPolynomial (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  Matrix.of fun i j => mvDeriv4 j (F i)

/-- Standard 4×4 symplectic matrix `Ω` with `Ω_{0,2} = -1, Ω_{2,0} = 1, Ω_{1,3} = -1, Ω_{3,1} = 1`. -/
def sympOmega (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 2 then -1
    else if i = 1 ∧ j = 3 then -1
    else if i = 2 ∧ j = 0 then 1
    else if i = 3 ∧ j = 1 then 1
    else 0

/-- Explicit 3×3 and 4×4 determinant formulas over any commutative ring `R`. -/
def det3 {R : Type*} [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

def det4 {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) : R :=
  M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
  M 0 1 * det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) +
  M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) -
  M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)

lemma det_matrix_of_fin4 {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) :
    (Matrix.of M).det = det4 M := by
  have h00 : Fin.succAbove (0 : Fin 4) 0 = 1 := by decide
  have h01 : Fin.succAbove (0 : Fin 4) 1 = 2 := by decide
  have h02 : Fin.succAbove (0 : Fin 4) 2 = 3 := by decide
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := by decide
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := by decide
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := by decide
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := by decide
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := by decide
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := by decide
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  have hs0 : Fin.succ (0 : Fin 3) = 1 := by decide
  have hs1 : Fin.succ (1 : Fin 3) = 2 := by decide
  have hs2 : Fin.succ (2 : Fin 3) = 3 := by decide
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.submatrix_apply, Matrix.det_fin_three,
             hs0, hs1, hs2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
             Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
             pow_zero, pow_one, det4, det3]
  have hp2 : (-1 : R) ^ (2 : ℕ) = 1 := by ring
  have hp3 : (-1 : R) ^ (3 : ℕ) = -1 := by ring
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := by decide
  rw [hv3, hp2, hp3]
  ring

lemma det_sympOmega (R : Type*) [CommRing R] : (sympOmega R).det = 1 := by
  rw [show sympOmega R = Matrix.of (fun i j => sympOmega R i j) from rfl, det_matrix_of_fin4]
  simp [det4, det3, sympOmega]

lemma jacMatrix_mul_sympOmega_mul_transpose {R : Type*} [CommRing R]
    (F : Fin 4 → MvPolynomial (Fin 4) R) (i j : Fin 4) :
    (jacMatrix F * sympOmega (MvPolynomial (Fin 4) R) * (jacMatrix F).transpose) i j =
    poissonBracket (F i) (F j) := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, jacMatrix, sympOmega, poissonBracket]
  ring

lemma jacMatrix_det_sq_eq_one (K : Type*) [Field K] [CharZero K] :
    (jacMatrix (classicalMap K)).det ^ 2 = 1 := by
  have hsymp : jacMatrix (classicalMap K) * sympOmega (MvPolynomial (Fin 4) K) *
      (jacMatrix (classicalMap K)).transpose = sympOmega (MvPolynomial (Fin 4) K) := by
    refine Matrix.ext fun i j => ?_
    rw [jacMatrix_mul_sympOmega_mul_transpose]
    rcases classical_poisson_brackets K with ⟨hPX, hZQ, hXQ, hPZ, hPQ, hZX⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    · simp [sympOmega, poissonBracket_self]
    · simp [sympOmega, hXQ]
    · simp [sympOmega]; rw [poissonBracket_antisymm, hPX]
    · simp [sympOmega]; rw [poissonBracket_antisymm, hZX, neg_zero]
    · simp [sympOmega]; rw [poissonBracket_antisymm, hXQ, neg_zero]
    · simp [sympOmega, poissonBracket_self]
    · simp [sympOmega]; rw [poissonBracket_antisymm, hPQ, neg_zero]
    · simp [sympOmega]; rw [poissonBracket_antisymm, hZQ]
    · simp [sympOmega, hPX]
    · simp [sympOmega, hPQ]
    · simp [sympOmega, poissonBracket_self]
    · simp [sympOmega, hPZ]
    · simp [sympOmega, hZX]
    · simp [sympOmega, hZQ]
    · simp [sympOmega]; rw [poissonBracket_antisymm, hPZ, neg_zero]
    · simp [sympOmega, poissonBracket_self]
  have hdet := congrArg Matrix.det hsymp
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_sympOmega, mul_one] at hdet
  simpa [sq] using hdet

/-- Universal naturality of `MvPolynomial.eval` under base-ring homomorphisms `f : R →+* S`. -/
private lemma mvEval_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (pt : Fin n → R) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.eval (fun j => f (pt j)) (MvPolynomial.map f P) = f (MvPolynomial.eval pt P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih]

/-- Explicit closed form of `weylFormalCoeffAt 0 (op.toWeylFormal_Q D)` in `MvPolynomial (Fin 4) ℚ`. -/
def mv2ToMv4_Q (P : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.rename (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1)
    (MvPolynomial.map (Int.castRingHom ℚ) P)

lemma eval_mv2ToMv4_Q (pt : Fin 4 → ℚ) (P : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval pt (mv2ToMv4_Q P) =
    MvPolynomial.eval ![pt 0, pt 1] (MvPolynomial.map (Int.castRingHom ℚ) P) := by
  unfold mv2ToMv4_Q
  rw [MvPolynomial.eval_rename]
  refine congrArg (fun v => MvPolynomial.eval v _) ?_
  funext i; fin_cases i <;> simp

lemma eval_bpoly_mv2ToMv4_Q (x q : ℤ) (p z : ℚ) (bp : BPoly) :
    MvPolynomial.eval ![(x : ℚ), (q : ℚ), p, z] (mv2ToMv4_Q (bpolyToMv bp)) =
    ((bpolyEval x q bp : ℤ) : ℚ) := by
  rw [eval_mv2ToMv4_Q]
  have hvec : ![![(x : ℚ), (q : ℚ), p, z] 0, ![(x : ℚ), (q : ℚ), p, z] 1] =
      fun j : Fin 2 => Int.castRingHom ℚ (![x, q] j) := by
    funext i; fin_cases i <;> rfl
  rw [hvec, mvEval_map, ← bpolyEval_eq_eval]; rfl

lemma mvDeriv4_mv2ToMv4_Q_0 (P : MvPolynomial (Fin 2) ℤ) :
    mvDeriv4 0 (mv2ToMv4_Q P) = mv2ToMv4_Q (mvDeriv 0 P) := by
  rw [MvPolynomial.as_sum P]
  unfold mv2ToMv4_Q
  simp only [map_sum, mvDeriv4_sum, mvDeriv_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial, mvDeriv4_monomial, mvDeriv_monomial]
  have hinj : Function.Injective (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hf0 : (Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m) 0 = m 0 :=
    Finsupp.mapDomain_apply_of_injective hinj m 0
  rw [hf0]
  split_ifs with h0
  · simp
  · rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial,
        map_mul (Int.castRingHom ℚ), map_natCast (Int.castRingHom ℚ)]
    refine congrArg (fun e => MvPolynomial.monomial e _) ?_
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have h0b : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 =
          (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 := Finsupp.mapDomain_apply_of_injective hinj (m - Finsupp.single 0 1) 0
      rw [hf0, h0b]; simp
    · simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, tsub_zero]
      have h1a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 1 = m 1 :=
        Finsupp.mapDomain_apply_of_injective hinj m 1
      have h1b : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 =
          (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 := Finsupp.mapDomain_apply_of_injective hinj (m - Finsupp.single 0 1) 1
      rw [h1a, h1b]; simp
    · have h2a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 2 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      have h2b : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) (m - Finsupp.single 0 1) 2 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [h2a, h2b]
    · have h3a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 3 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      have h3b : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) (m - Finsupp.single 0 1) 3 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [h3a, h3b]

lemma mvDeriv4_mv2ToMv4_Q_1 (P : MvPolynomial (Fin 2) ℤ) :
    mvDeriv4 1 (mv2ToMv4_Q P) = mv2ToMv4_Q (mvDeriv 1 P) := by
  rw [MvPolynomial.as_sum P]
  unfold mv2ToMv4_Q
  simp only [map_sum, mvDeriv4_sum, mvDeriv_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial, mvDeriv4_monomial, mvDeriv_monomial]
  have hinj : Function.Injective (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hf1 : (Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m) 1 = m 1 :=
    Finsupp.mapDomain_apply_of_injective hinj m 1
  rw [hf1]
  split_ifs with h1
  · simp
  · rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial,
        map_mul (Int.castRingHom ℚ), map_natCast (Int.castRingHom ℚ)]
    refine congrArg (fun e => MvPolynomial.monomial e _) ?_
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl
    · simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, tsub_zero]
      have h0a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 0 = m 0 :=
        Finsupp.mapDomain_apply_of_injective hinj m 0
      have h0b : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 =
          (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 := Finsupp.mapDomain_apply_of_injective hinj (m - Finsupp.single 1 1) 0
      rw [h0a, h0b]; simp
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have h1b : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 =
          (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 := Finsupp.mapDomain_apply_of_injective hinj (m - Finsupp.single 1 1) 1
      rw [hf1, h1b]; simp
    · have h2a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 2 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      have h2b : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) (m - Finsupp.single 1 1) 2 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [h2a, h2b]
    · have h3a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 3 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      have h3b : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) (m - Finsupp.single 1 1) 3 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [h3a, h3b]

lemma mvDeriv4_mv2ToMv4_Q_2 (P : MvPolynomial (Fin 2) ℤ) : mvDeriv4 2 (mv2ToMv4_Q P) = 0 := by
  rw [MvPolynomial.as_sum P]; unfold mv2ToMv4_Q; simp only [map_sum, mvDeriv4_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial, mvDeriv4_monomial]
  have h2 : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 2 = 0 :=
    Finsupp.mapDomain_of_notMem_range m 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
  simp [h2]

lemma mvDeriv4_mv2ToMv4_Q_3 (P : MvPolynomial (Fin 2) ℤ) : mvDeriv4 3 (mv2ToMv4_Q P) = 0 := by
  rw [MvPolynomial.as_sum P]; unfold mv2ToMv4_Q; simp only [map_sum, mvDeriv4_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial, mvDeriv4_monomial]
  have h3 : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 3 = 0 :=
    Finsupp.mapDomain_of_notMem_range m 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
  simp [h3]

lemma weylFormalCoeffAt_0_mul (A B : WeylA2Formal ℚ) :
    weylFormalCoeffAt 0 (A * B) = weylFormalCoeffAt 0 A * weylFormalCoeffAt 0 B := by
  have hsingle : ∀ (m₁ m₂ : PolyMonom4) (p₁ p₂ : Polynomial ℚ),
      weylFormalCoeffAt 0 (WeylA2Param.single (ħ := Polynomial.X) m₁ p₁ * WeylA2Param.single m₂ p₂) =
      MvPolynomial.monomial (polyMonom4ToExp m₁) (p₁.coeff 0) *
      MvPolynomial.monomial (polyMonom4ToExp m₂) (p₂.coeff 0) := fun m₁ m₂ p₁ p₂ => by
    have hmul : WeylA2Param.single (ħ := Polynomial.X) m₁ p₁ * WeylA2Param.single m₂ p₂ =
        (p₁ * p₂) • WeylA2Param.mulMonom Polynomial.X m₁ m₂ := by
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, map_smul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2InvXParam.single_mul_single]
      congr 1
      unfold WeylA2Param.mulMonom WeylA2InvXParam.mulMonom
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hle : j ≤ m₂.ax ∧ l ≤ m₂.bq
      · rw [WeylA2Param.embedInvX_single]; congr 1
        unfold PolyMonom4.toMonom4 PolyMonom4.shift Monom4.shift
        simp only [Monom4.mk.injEq, and_true]; omega
      · push Not at hle
        have hz : WeylA2InvXParam.pbwCoeff m₁.toMonom4 m₂.toMonom4 j l = 0 := by
          unfold WeylA2InvXParam.pbwCoeff PolyMonom4.toMonom4
          by_cases hj : j ≤ m₂.ax
          · rw [fallingFact_nat_eq_zero_of_lt m₂.bq l (hle hj)]; simp
          · rw [fallingFact_nat_eq_zero_of_lt m₂.ax j (by omega)]; simp
        have hz' : WeylA2Param.pbwCoeff m₁ m₂ j l = 0 := hz
        simp [hz, hz']
    rw [hmul]; unfold WeylA2Param.mulMonom
    rw [Finset.smul_sum, weylFormalCoeffAt_sum]
    rw [Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range m₁.cp,
        weylFormalCoeffAt 0 ((p₁ * p₂) • ∑ l ∈ Finset.range (m₁.dz + 1),
          WeylA2Param.single (PolyMonom4.shift m₁ m₂ (x + 1) l)
            ((WeylA2Param.pbwCoeff m₁ m₂ (x + 1) l : Polynomial ℚ) * Polynomial.X ^ (x + 1 + l))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Finset.smul_sum, weylFormalCoeffAt_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [WeylA2Param.smul_single, weylFormalCoeffAt_single,
          mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ (x + 1) l : Polynomial ℚ)), ← mul_assoc,
          Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X_pow', ite_eq_right (by omega), zero_mul,
          map_zero]
    rw [hrest, zero_add, Finset.smul_sum, weylFormalCoeffAt_sum, Finset.sum_range_succ']
    have hrest_l : ∑ x ∈ Finset.range m₁.dz,
        weylFormalCoeffAt 0 ((p₁ * p₂) • WeylA2Param.single (PolyMonom4.shift m₁ m₂ 0 (x + 1))
          ((WeylA2Param.pbwCoeff m₁ m₂ 0 (x + 1) : Polynomial ℚ) * Polynomial.X ^ (0 + (x + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [WeylA2Param.smul_single, weylFormalCoeffAt_single,
          mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ 0 (x + 1) : Polynomial ℚ)), ← mul_assoc,
          Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X_pow', ite_eq_right (by omega), zero_mul,
          map_zero]
    rw [hrest_l, zero_add, WeylA2Param.smul_single, weylFormalCoeffAt_single, polyMonom4ToExp_add,
        MvPolynomial.monomial_mul_monomial]
    simp [WeylA2Param.pbwCoeff, fallingFact]
  rw [WeylA2Param.eq_sum_single A, WeylA2Param.eq_sum_single B]
  unfold Finsupp.sum
  rw [Finset.sum_mul, weylFormalCoeffAt_sum, weylFormalCoeffAt_sum, weylFormalCoeffAt_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum, weylFormalCoeffAt_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [hsingle, weylFormalCoeffAt_single, weylFormalCoeffAt_single]

/-- Exact explicit formula for `weylFormalCoeffAt 0 (op.toWeylFormal_Q D)`. -/
lemma weylFormalCoeffAt_0_FormalQuadOp (D : ℤ) (op : FormalQuadOp) :
    weylFormalCoeffAt 0 (op.toWeylFormal_Q D) =
    MvPolynomial.C ((1 : ℚ) / (D : ℚ)) * (
      mv2ToMv4_Q (bpolyToMv op.c20) * (MvPolynomial.X 2 * MvPolynomial.X 2) +
      mv2ToMv4_Q (bpolyToMv op.c11) * (MvPolynomial.X 2 * MvPolynomial.X 3) +
      mv2ToMv4_Q (bpolyToMv op.c02) * (MvPolynomial.X 3 * MvPolynomial.X 3) +
      mv2ToMv4_Q (bpolyToMv op.c10_0) * MvPolynomial.X 2 +
      mv2ToMv4_Q (bpolyToMv op.c01_0) * MvPolynomial.X 3 +
      mv2ToMv4_Q (bpolyToMv op.c00_0)) := by
  have hC : ∀ c : ℚ, weylFormalCoeffAt 0 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C c)) =
      MvPolynomial.C c := fun c => by
    change weylFormalCoeffAt 0 (WeylA2Param.single PolyMonom4.one (Polynomial.C c)) = _
    rw [weylFormalCoeffAt_single]
    have h0 : polyMonom4ToExp PolyMonom4.one = 0 := by ext i; fin_cases i <;> simp [polyMonom4ToExp, PolyMonom4.one]
    rw [h0, Polynomial.coeff_C_zero]; rfl
  have hX : weylFormalCoeffAt 0 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X) = 0 := by
    change weylFormalCoeffAt 0 (WeylA2Param.single PolyMonom4.one Polynomial.X) = 0
    rw [weylFormalCoeffAt_single]; simp
  have hX2 : weylFormalCoeffAt 0 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.X ^ 2)) = 0 := by
    change weylFormalCoeffAt 0 (WeylA2Param.single PolyMonom4.one (Polynomial.X ^ 2)) = 0
    rw [weylFormalCoeffAt_single]; simp
  have hP : weylFormalCoeffAt 0 (WeylA2Param.P : WeylA2Formal ℚ) = MvPolynomial.X 2 := by
    change weylFormalCoeffAt 0 (WeylA2Param.single ⟨0, 0, 1, 0⟩ 1) = _
    rw [weylFormalCoeffAt_single]
    have he : polyMonom4ToExp ⟨0, 0, 1, 0⟩ = Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp [polyMonom4ToExp]
    simp [he, MvPolynomial.X]
  have hZ : weylFormalCoeffAt 0 (WeylA2Param.Z : WeylA2Formal ℚ) = MvPolynomial.X 3 := by
    change weylFormalCoeffAt 0 (WeylA2Param.single ⟨0, 0, 0, 1⟩ 1) = _
    rw [weylFormalCoeffAt_single]
    have he : polyMonom4ToExp ⟨0, 0, 0, 1⟩ = Finsupp.single 3 1 := by
      ext i; fin_cases i <;> simp [polyMonom4ToExp]
    simp [he, MvPolynomial.X]
  have hmv : ∀ P : MvPolynomial (Fin 2) ℤ, weylFormalCoeffAt 0 (mvToWeylFormal_Q P) = mv2ToMv4_Q P := fun P => by
    change weylFormalCoeffAt 0 (P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ (Polynomial.C (c : ℚ))) = _
    unfold Finsupp.sum
    rw [weylFormalCoeffAt_sum]
    conv_rhs => rw [MvPolynomial.as_sum P]
    unfold mv2ToMv4_Q; simp only [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [weylFormalCoeffAt_single, MvPolynomial.map_monomial, MvPolynomial.rename_monomial]
    simp only [Polynomial.coeff_C_zero, eq_intCast]
    refine congrArg (fun e => MvPolynomial.monomial e _) ?_
    ext k
    have hinj : Function.Injective (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    fin_cases k
    · have := Finsupp.mapDomain_apply_of_injective hinj m 0; simpa [polyMonom4ToExp] using this.symm
    · have := Finsupp.mapDomain_apply_of_injective hinj m 1; simpa [polyMonom4ToExp] using this.symm
    · have h2 : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 2 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [polyMonom4ToExp, h2]
    · have h3 : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 3 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [polyMonom4ToExp, h3]
  unfold FormalQuadOp.toWeylFormal_Q
  simp only [weylFormalCoeffAt_0_mul, weylFormalCoeffAt_add, hC, hX, hX2, hP, hZ, hmv,
             zero_mul, add_zero]

/-- Cleared integer Jacobian entries at `P1 = (1, 1, 0, 0)` for a `FormalQuadOp`. -/
def jacRowAt11 (op : FormalQuadOp) : Fin 4 → ℤ :=
  ![bpolyEval 1 1 (bpolyDx op.c00_0),
    bpolyEval 1 1 (bpolyDq op.c00_0),
    bpolyEval 1 1 op.c10_0,
    bpolyEval 1 1 op.c01_0]

lemma eval_deriv_FormalQuadOp_at_11 (D : ℤ) (op : FormalQuadOp) (j : Fin 4) :
    MvPolynomial.eval ![(1 : ℚ), 1, 0, 0] (mvDeriv4 j (weylFormalCoeffAt 0 (op.toWeylFormal_Q D))) =
    ((1 : ℚ) / (D : ℚ)) * ((jacRowAt11 op j : ℤ) : ℚ) := by
  rw [weylFormalCoeffAt_0_FormalQuadOp, mvDeriv4_C_mul]
  simp only [map_mul, MvPolynomial.eval_C]
  apply congrArg (((1 : ℚ) / (D : ℚ)) * ·)
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have hpt2 : ![(1 : ℚ), 1, 0, 0] 2 = 0 := rfl
  have hpt3 : ![(1 : ℚ), 1, 0, 0] 3 = 0 := rfl
  have h11 : ![(1 : ℚ), 1, 0, 0] = ![((1 : ℤ) : ℚ), ((1 : ℤ) : ℚ), 0, 0] := by simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl | rfl
  · simp only [mvDeriv4_add, mvDeriv4_mul, mvDeriv4_X, mvDeriv4_mv2ToMv4_Q_0,
               h02, h03, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_X,
               hpt2, hpt3, mul_zero, zero_mul, add_zero, zero_add]
    rw [← bpolyToMv_dx, h11, eval_bpoly_mv2ToMv4_Q]; rfl
  · simp only [mvDeriv4_add, mvDeriv4_mul, mvDeriv4_X, mvDeriv4_mv2ToMv4_Q_1,
               h12, h13, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_X,
               hpt2, hpt3, mul_zero, zero_mul, add_zero, zero_add]
    rw [← bpolyToMv_dq, h11, eval_bpoly_mv2ToMv4_Q]; rfl
  · simp only [mvDeriv4_add, mvDeriv4_mul, mvDeriv4_X, mvDeriv4_mv2ToMv4_Q_2,
               h23, ↓reduceIte, map_add, map_mul, map_one, MvPolynomial.eval_X,
               hpt2, hpt3, mul_zero, zero_mul, mul_one, add_zero, zero_add]
    rw [h11, eval_bpoly_mv2ToMv4_Q]; rfl
  · simp only [mvDeriv4_add, mvDeriv4_mul, mvDeriv4_X, mvDeriv4_mv2ToMv4_Q_3,
               h32, ↓reduceIte, map_add, map_mul, map_one, MvPolynomial.eval_X,
               hpt2, hpt3, mul_zero, zero_mul, mul_one, add_zero, zero_add]
    rw [h11, eval_bpoly_mv2ToMv4_Q]; rfl

def jacAt11Int : Fin 4 → Fin 4 → ℤ :=
  ![jacRowAt11 Xhat_fop, jacRowAt11 Qhat_fop, jacRowAt11 Phat_fop, jacRowAt11 Zhat_fop]

private lemma det_jacAt11Int_eq : det4 jacAt11Int = D_X * D_Q * D_P * D_Z := by rfl

/-- **Exact Jacobian Determinant Theorem over Every Char-0 Field `K`:**
    `(jacMatrix (classicalMap K)).det = 1` IDENTICALLY in `MvPolynomial (Fin 4) K`! -/
theorem classicalMap_jacDet_eq_one (K : Type*) [Field K] [CharZero K] :
    (jacMatrix (classicalMap K)).det = 1 := by
  have hdet_Q : (jacMatrix classicalMap_Q).det = 1 := by
    have hsq := jacMatrix_det_sq_eq_one ℚ
    have hmap_id : classicalMap ℚ = classicalMap_Q := by
      funext i; simp [classicalMap, MvPolynomial.map_id]
    rw [hmap_id] at hsq
    have hfac : ((jacMatrix classicalMap_Q).det - 1) * ((jacMatrix classicalMap_Q).det + 1) = 0 := by
      have : ((jacMatrix classicalMap_Q).det - 1) * ((jacMatrix classicalMap_Q).det + 1) =
          (jacMatrix classicalMap_Q).det ^ 2 - 1 := by ring
      rw [this, hsq, sub_self]
    rcases mul_eq_zero.mp hfac with hpos | hneg
    · exact sub_eq_zero.mp hpos
    · exfalso
      have hdet_neg : (jacMatrix classicalMap_Q).det = -1 := eq_neg_of_add_eq_zero_left hneg
      -- Evaluate `det` at `P1 = ![1, 1, 0, 0]` to show `eval P1 det = 1 ≠ -1`!
      set pt : Fin 4 → ℚ := ![1, 1, 0, 0]
      have hev_neg : MvPolynomial.eval pt (jacMatrix classicalMap_Q).det = -1 := by
        rw [hdet_neg, map_neg, map_one]
      have hmat : (MvPolynomial.eval pt).mapMatrix (jacMatrix classicalMap_Q) =
          Matrix.diagonal ![(1 : ℚ) / (D_X : ℚ), (1 : ℚ) / (D_Q : ℚ),
                            (1 : ℚ) / (D_P : ℚ), (1 : ℚ) / (D_Z : ℚ)] *
          (Int.castRingHom ℚ).mapMatrix (Matrix.of jacAt11Int) := by
        refine Matrix.ext fun i j => ?_
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_mul,
                   jacMatrix, Matrix.of_apply]
        fin_cases i
        · simpa [classicalMap_Q, Xcl_Q, Xhat_hbar, jacAt11Int] using
            eval_deriv_FormalQuadOp_at_11 D_X Xhat_fop j
        · simpa [classicalMap_Q, Qcl_Q, Qhat_hbar, jacAt11Int] using
            eval_deriv_FormalQuadOp_at_11 D_Q Qhat_fop j
        · simpa [classicalMap_Q, Pcl_Q, Phat_hbar, jacAt11Int] using
            eval_deriv_FormalQuadOp_at_11 D_P Phat_fop j
        · simpa [classicalMap_Q, Zcl_Q, Zhat_hbar, jacAt11Int] using
            eval_deriv_FormalQuadOp_at_11 D_Z Zhat_fop j
      have hev_pos : MvPolynomial.eval pt (jacMatrix classicalMap_Q).det = 1 := by
        rw [RingHom.map_det, hmat, Matrix.det_mul, Matrix.det_diagonal,
            ← RingHom.map_det, det_matrix_of_fin4, det_jacAt11Int_eq]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
                   Matrix.cons_val_two, Matrix.cons_val_three, eq_intCast, Int.cast_mul]
        have hX := D_X_ne_zero'; have hQ := D_Q_ne_zero'
        have hP := D_P_ne_zero'; have hZ := D_Z_ne_zero'
        calc ((1 : ℚ) / D_X * (1 / D_Q) * (1 / D_P) * (1 / D_Z)) * (D_X * D_Q * D_P * D_Z)
            = ((1 / D_X) * D_X) * ((1 / D_Q) * D_Q) * ((1 / D_P) * D_P) * ((1 / D_Z) * D_Z) := by ring
          _ = 1 := by rw [one_div_mul_cancel hX, one_div_mul_cancel hQ,
                          one_div_mul_cancel hP, one_div_mul_cancel hZ]; ring
      rw [hev_pos] at hev_neg
      norm_num at hev_neg
  have hjac_map : jacMatrix (classicalMap K) =
      (MvPolynomial.map (Rat.castHom K)).mapMatrix (jacMatrix classicalMap_Q) := by
    refine Matrix.ext fun i j => ?_
    simp [jacMatrix, classicalMap, mvDeriv4_map]
  rw [hjac_map, ← RingHom.map_det, hdet_Q, map_one]

/-- Exact `ℚ⁴` collision point `P1 = (1, 1, 0, 0)` and `P2 = (-1, 3, p2_num/p2_den, z2_num/z2_den)`
    from `anc/dc2_counterexample_pure_Q.json`. -/
def p2_num : ℤ := 88103813040386692024781802881064492402223797
def p2_den : ℤ := 14229446019923788538199890140197482878720
def z2_num : ℤ := 22813050813599171462000081327006866389
def z2_den : ℤ := 4464849947450987540450417272175008

def collisionP1 (K : Type*) [Field K] : Fin 4 → K := ![1, 1, 0, 0]
def collisionP2 (K : Type*) [Field K] : Fin 4 → K :=
  ![-1, 3, (p2_num : K) / (p2_den : K), (z2_num : K) / (z2_den : K)]

/-- Cleared integer collision test for a `FormalQuadOp`: checks
    `op_cl(1, 1, 0, 0) = op_cl(-1, 3, p2_num/p2_den, z2_num/z2_den)` after multiplying by `D * p2_den^2 * z2_den^2`. -/
def checkCollisionOp (op : FormalQuadOp) : Bool :=
  let v1 := bpolyEval 1 1 op.c00_0 * (p2_den * p2_den) * (z2_den * z2_den)
  let c20 := bpolyEval (-1) 3 op.c20
  let c11 := bpolyEval (-1) 3 op.c11
  let c02 := bpolyEval (-1) 3 op.c02
  let c10 := bpolyEval (-1) 3 op.c10_0
  let c01 := bpolyEval (-1) 3 op.c01_0
  let c00 := bpolyEval (-1) 3 op.c00_0
  let v2 := c20 * (p2_num * p2_num) * (z2_den * z2_den) +
            c11 * (p2_num * p2_den) * (z2_num * z2_den) +
            c02 * (p2_den * p2_den) * (z2_num * z2_num) +
            c10 * (p2_num * p2_den) * (z2_den * z2_den) +
            c01 * (p2_den * p2_den) * (z2_num * z2_den) +
            c00 * (p2_den * p2_den) * (z2_den * z2_den)
  v1 == v2

private lemma checkCollision_X_ok : checkCollisionOp Xhat_fop = true := by rfl
private lemma checkCollision_Q_ok : checkCollisionOp Qhat_fop = true := by rfl
private lemma checkCollision_P_ok : checkCollisionOp Phat_fop = true := by rfl
private lemma checkCollision_Z_ok : checkCollisionOp Zhat_fop = true := by rfl

private lemma p2_den_ne_zero : (p2_den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
private lemma z2_den_ne_zero : (z2_den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)

private lemma eval_collision_of_check {D : ℤ} {op : FormalQuadOp}
    (h : checkCollisionOp op = true) :
    MvPolynomial.eval (collisionP1 ℚ) (weylFormalCoeffAt 0 (op.toWeylFormal_Q D)) =
    MvPolynomial.eval (collisionP2 ℚ) (weylFormalCoeffAt 0 (op.toWeylFormal_Q D)) := by
  unfold checkCollisionOp at h
  rw [beq_iff_eq] at h
  have hQ : ((bpolyEval 1 1 op.c00_0 * (p2_den * p2_den) * (z2_den * z2_den) : ℤ) : ℚ) =
      ((bpolyEval (-1) 3 op.c20 * (p2_num * p2_num) * (z2_den * z2_den) +
        bpolyEval (-1) 3 op.c11 * (p2_num * p2_den) * (z2_num * z2_den) +
        bpolyEval (-1) 3 op.c02 * (p2_den * p2_den) * (z2_num * z2_num) +
        bpolyEval (-1) 3 op.c10_0 * (p2_num * p2_den) * (z2_den * z2_den) +
        bpolyEval (-1) 3 op.c01_0 * (p2_den * p2_den) * (z2_num * z2_den) +
        bpolyEval (-1) 3 op.c00_0 * (p2_den * p2_den) * (z2_den * z2_den) : ℤ) : ℚ) :=
    congrArg (Int.cast : ℤ → ℚ) h
  rw [weylFormalCoeffAt_0_FormalQuadOp]
  have hp1_2 : collisionP1 ℚ 2 = 0 := rfl
  have hp1_3 : collisionP1 ℚ 3 = 0 := rfl
  have hp2_2 : collisionP2 ℚ 2 = (p2_num : ℚ) / p2_den := rfl
  have hp2_3 : collisionP2 ℚ 3 = (z2_num : ℚ) / z2_den := rfl
  simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
             hp1_2, hp1_3, hp2_2, hp2_3, mul_zero, zero_add]
  apply congrArg (((1 : ℚ) / (D : ℚ)) * ·)
  have h1 : MvPolynomial.eval (collisionP1 ℚ) (mv2ToMv4_Q (bpolyToMv op.c00_0)) =
      ((bpolyEval 1 1 op.c00_0 : ℤ) : ℚ) := by
    have hp1 : collisionP1 ℚ = ![((1 : ℤ) : ℚ), ((1 : ℤ) : ℚ), 0, 0] := by
      funext i; fin_cases i <;> simp [collisionP1]
    rw [hp1]; exact eval_bpoly_mv2ToMv4_Q 1 1 0 0 op.c00_0
  have hm1_eq : collisionP2 ℚ =
      ![((-1 : ℤ) : ℚ), ((3 : ℤ) : ℚ), (p2_num : ℚ) / p2_den, (z2_num : ℚ) / z2_den] := by
    funext i; fin_cases i <;> simp [collisionP2]
  rw [h1, hm1_eq, eval_bpoly_mv2ToMv4_Q, eval_bpoly_mv2ToMv4_Q, eval_bpoly_mv2ToMv4_Q,
      eval_bpoly_mv2ToMv4_Q, eval_bpoly_mv2ToMv4_Q, eval_bpoly_mv2ToMv4_Q]
  have hp := p2_den_ne_zero
  have hz := z2_den_ne_zero
  have hden : ((p2_den : ℚ) * p2_den) * ((z2_den : ℚ) * z2_den) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp hp) (mul_ne_zero hz hz)
  apply mul_right_cancel₀ hden
  push_cast at hQ
  calc ((bpolyEval 1 1 op.c00_0 : ℤ) : ℚ) * (((p2_den : ℚ) * p2_den) * ((z2_den : ℚ) * z2_den))
      = ((bpolyEval 1 1 op.c00_0 : ℤ) : ℚ) * ((p2_den : ℚ) * p2_den) * ((z2_den : ℚ) * z2_den) := by ring
    _ = _ := by
        rw [hQ]
        have hpd : ((p2_num : ℚ) / p2_den) * p2_den = p2_num := div_mul_cancel₀ _ hp
        have hzd : ((z2_num : ℚ) / z2_den) * z2_den = z2_num := div_mul_cancel₀ _ hz
        have h1' : (((p2_num : ℚ) / p2_den) * ((p2_num : ℚ) / p2_den)) * ((p2_den : ℚ) * p2_den) =
            (p2_num : ℚ) * p2_num := by
          calc _ = (((p2_num : ℚ) / p2_den) * p2_den) * (((p2_num : ℚ) / p2_den) * p2_den) := by ring
            _ = _ := by rw [hpd]
        have h2' : (((z2_num : ℚ) / z2_den) * ((z2_num : ℚ) / z2_den)) * ((z2_den : ℚ) * z2_den) =
            (z2_num : ℚ) * z2_num := by
          calc _ = (((z2_num : ℚ) / z2_den) * z2_den) * (((z2_num : ℚ) / z2_den) * z2_den) := by ring
            _ = _ := by rw [hzd]
        have h3' : ((p2_num : ℚ) / p2_den) * ((p2_den : ℚ) * p2_den) = (p2_num : ℚ) * p2_den := by
          calc _ = (((p2_num : ℚ) / p2_den) * p2_den) * p2_den := by ring
            _ = _ := by rw [hpd]
        have h4' : ((z2_num : ℚ) / z2_den) * ((z2_den : ℚ) * z2_den) = (z2_num : ℚ) * z2_den := by
          calc _ = (((z2_num : ℚ) / z2_den) * z2_den) * z2_den := by ring
            _ = _ := by rw [hzd]
        calc _ = ((bpolyEval (-1) 3 op.c20 : ℤ) : ℚ) *
                  ((((p2_num : ℚ) / p2_den) * ((p2_num : ℚ) / p2_den)) * ((p2_den : ℚ) * p2_den)) *
                  ((z2_den : ℚ) * z2_den) +
                ((bpolyEval (-1) 3 op.c11 : ℤ) : ℚ) *
                  (((p2_num : ℚ) / p2_den) * ((p2_den : ℚ) * p2_den)) *
                  (((z2_num : ℚ) / z2_den) * ((z2_den : ℚ) * z2_den)) +
                ((bpolyEval (-1) 3 op.c02 : ℤ) : ℚ) *
                  ((p2_den : ℚ) * p2_den) *
                  ((((z2_num : ℚ) / z2_den) * ((z2_num : ℚ) / z2_den)) * ((z2_den : ℚ) * z2_den)) +
                ((bpolyEval (-1) 3 op.c10_0 : ℤ) : ℚ) *
                  (((p2_num : ℚ) / p2_den) * ((p2_den : ℚ) * p2_den)) *
                  ((z2_den : ℚ) * z2_den) +
                ((bpolyEval (-1) 3 op.c01_0 : ℤ) : ℚ) *
                  ((p2_den : ℚ) * p2_den) *
                  (((z2_num : ℚ) / z2_den) * ((z2_den : ℚ) * z2_den)) +
                ((bpolyEval (-1) 3 op.c00_0 : ℤ) : ℚ) *
                  ((p2_den : ℚ) * p2_den) * ((z2_den : ℚ) * z2_den) := by
                rw [h1', h2', h3', h4']
          _ = _ := by ring

/-- **Exact Collision in `K⁴` over Every Char-0 Field `K`:**
    `collisionP1 K ≠ collisionP2 K`, yet `classicalMap K` sends both points to the exact same image! -/
theorem classicalMap_collision (K : Type*) [Field K] [CharZero K] :
    collisionP1 K ≠ collisionP2 K ∧
    ∀ i : Fin 4, MvPolynomial.eval (collisionP1 K) (classicalMap K i) =
                 MvPolynomial.eval (collisionP2 K) (classicalMap K i) := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    simp only [collisionP1, collisionP2, Matrix.cons_val_zero] at h0
    have h2 : (2 : K) = 0 := by
      calc (2 : K) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [← h0]
        _ = 0 := add_neg_cancel _
    exact (by norm_num : (2 : K) ≠ 0) h2
  · intro i
    have hP1 : collisionP1 K = fun j => Rat.castHom K (collisionP1 ℚ j) := by
      ext j; fin_cases j <;> simp [collisionP1]
    have hP2 : collisionP2 K = fun j => Rat.castHom K (collisionP2 ℚ j) := by
      ext j; fin_cases j <;> simp [collisionP2]
    have hev_map : ∀ (pt : Fin 4 → ℚ) (P : MvPolynomial (Fin 4) ℚ),
        MvPolynomial.eval (fun j => Rat.castHom K (pt j)) (MvPolynomial.map (Rat.castHom K) P) =
        Rat.castHom K (MvPolynomial.eval pt P) := fun pt P => mvEval_map (Rat.castHom K) pt P
    rw [classicalMap, hP1, hP2, hev_map, hev_map]
    apply congrArg (Rat.castHom K)
    fin_cases i
    · exact eval_collision_of_check checkCollision_X_ok
    · exact eval_collision_of_check checkCollision_Q_ok
    · exact eval_collision_of_check checkCollision_P_ok
    · exact eval_collision_of_check checkCollision_Z_ok

/-- **Canonical Statement of the 4-Variable Jacobian Conjecture `JC₄(K)`:**
    Every polynomial map `F : K⁴ → K⁴` with `det(DF) = 1` admits a polynomial left-inverse `G`
    (under polynomial composition `MvPolynomial.aeval F (G i) = MvPolynomial.X i`). -/
def JacobianConjecture4 (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ F : Fin 4 → MvPolynomial (Fin 4) K, (jacMatrix F).det = 1 →
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      ∀ i : Fin 4, MvPolynomial.aeval F (G i) = MvPolynomial.X i

/-- **Canonical Statement of the 2-Degree-of-Freedom Poisson Conjecture `PC₂(K)`:**
    Every Poisson endomorphism of `K[x, q, p, z]` preserving all 6 canonical brackets is invertible. -/
def PoissonConjecture2 (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ F : Fin 4 → MvPolynomial (Fin 4) K,
    (poissonBracket (F 2) (F 0) = 1 ∧ poissonBracket (F 3) (F 1) = 1 ∧
     poissonBracket (F 0) (F 1) = 0 ∧ poissonBracket (F 2) (F 3) = 0 ∧
     poissonBracket (F 2) (F 1) = 0 ∧ poissonBracket (F 3) (F 0) = 0) →
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      ∀ i : Fin 4, MvPolynomial.aeval F (G i) = MvPolynomial.X i

private lemma mvEval_aeval {n : ℕ} {K : Type*} [CommRing K]
    (pt : Fin n → K) (F : Fin n → MvPolynomial (Fin n) K) (P : MvPolynomial (Fin n) K) :
    MvPolynomial.eval pt (MvPolynomial.aeval F P) =
    MvPolynomial.eval (fun j => MvPolynomial.eval pt (F j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih]

/-- No polynomial map `G` can be a left-inverse of `classicalMap K` (immediate from collision!). -/
theorem classicalMap_no_polynomial_inverse (K : Type*) [Field K] [CharZero K] :
    ¬ ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
        ∀ i : Fin 4, MvPolynomial.aeval (classicalMap K) (G i) = MvPolynomial.X i := by
  rintro ⟨G, hG⟩
  rcases classicalMap_collision K with ⟨hne, hcoll⟩
  apply hne
  ext i
  have h1 := congrArg (MvPolynomial.eval (collisionP1 K)) (hG i)
  have h2 := congrArg (MvPolynomial.eval (collisionP2 K)) (hG i)
  rw [mvEval_aeval, MvPolynomial.eval_X] at h1 h2
  have hfun : (fun j => MvPolynomial.eval (collisionP1 K) (classicalMap K j)) =
      (fun j => MvPolynomial.eval (collisionP2 K) (classicalMap K j)) := funext hcoll
  rw [← h1, hfun, h2]

/-- **UNCONDITIONAL DISPROOF OF `JC₄(K)` OVER EVERY CHARACTERISTIC-ZERO FIELD `K`.** -/
theorem not_jacobian_conjecture_4 (K : Type*) [Field K] [CharZero K] :
    ¬ JacobianConjecture4 K := fun hjc4 =>
  classicalMap_no_polynomial_inverse K (hjc4 (classicalMap K) (classicalMap_jacDet_eq_one K))

/-- **UNCONDITIONAL DISPROOF OF `PC₂(K)` OVER EVERY CHARACTERISTIC-ZERO FIELD `K`.** -/
theorem not_poisson_conjecture_2 (K : Type*) [Field K] [CharZero K] :
    ¬ PoissonConjecture2 K := fun hpc2 =>
  classicalMap_no_polynomial_inverse K (hpc2 (classicalMap K) (classical_poisson_brackets K))

end

end ClassicalLimitPC2JC4

/-! ### Section 4: Sharp Minimal Nonlinear Momentum-Degree Contrast (`deg_{p,z} ≤ 1` vs `(2,2,2,2)`) -/

section MomentumDegreeMinimality

noncomputable section

/-- Momentum-degree predicate `deg_{p,z}(A) ≤ d` on `WeylA2 K`. -/
def momDegLe {K : Type*} [CommRing K] (d : ℕ) (A : WeylA2 K) : Prop :=
  ∀ m ∈ A.toFinsupp.support, m.momDeg ≤ d

/-- Extract the `(cp, dz)`-slot of `A : WeylA2 K` as a polynomial in `K[x, q]`. -/
def slotPolyXQ {K : Type*} [CommRing K] (c d : ℕ) (A : WeylA2 K) : MvPolynomial (Fin 2) K :=
  A.toFinsupp.sum fun m r =>
    if m.cp = c ∧ m.dz = d then
      MvPolynomial.monomial (Finsupp.single 0 m.ax + Finsupp.single 1 m.bq) r
    else 0

/-- Formal partial derivative on `MvPolynomial (Fin 2) K` (`0 = x`, `1 = q`) over any `CommRing K`. -/
def mvDeriv2 {K : Type*} [CommRing K] (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K :=
  P.coeff.sum fun m c =>
    if m i = 0 then 0 else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : K) * c)

lemma mvDeriv2_zero {K : Type*} [CommRing K] (i : Fin 2) :
    mvDeriv2 i (0 : MvPolynomial (Fin 2) K) = 0 := by simp [mvDeriv2, AddMonoidAlgebra.coeff_zero]

lemma mvDeriv2_monomial {K : Type*} [CommRing K] (i : Fin 2) (m : Fin 2 →₀ ℕ) (c : K) :
    mvDeriv2 i (MvPolynomial.monomial m c) =
    if m i = 0 then 0 else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : K) * c) := by
  unfold mvDeriv2
  rw [MvPolynomial.sum_monomial_eq (by simp)]

lemma mvDeriv2_add {K : Type*} [CommRing K] (i : Fin 2) (P Q : MvPolynomial (Fin 2) K) :
    mvDeriv2 i (P + Q) = mvDeriv2 i P + mvDeriv2 i Q := by
  unfold mvDeriv2
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun m a b => ?_)
  split_ifs <;> simp [mul_add, map_add]

lemma mvDeriv2_sum {K : Type*} [CommRing K] {ι : Type*} (i : Fin 2) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) K) :
    mvDeriv2 i (∑ j ∈ s, f j) = ∑ j ∈ s, mvDeriv2 i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvDeriv2_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, mvDeriv2_add, ih]

lemma mvDeriv2_C {K : Type*} [CommRing K] (i : Fin 2) (c : K) :
    mvDeriv2 i (MvPolynomial.C c) = 0 := by
  change mvDeriv2 i (MvPolynomial.monomial 0 c) = 0
  rw [mvDeriv2_monomial]; simp

lemma mvDeriv2_X {K : Type*} [CommRing K] (i j : Fin 2) :
    mvDeriv2 i (MvPolynomial.X j : MvPolynomial (Fin 2) K) = if i = j then 1 else 0 := by
  change mvDeriv2 i (MvPolynomial.monomial (Finsupp.single j 1) (1 : K)) = _
  rw [mvDeriv2_monomial]
  by_cases hij : i = j
  · subst hij; simp
  · have : (Finsupp.single j (1 : ℕ)) i = 0 := by simp [Ne.symm hij]
    simp [this, hij]

lemma mvDeriv2_mul {K : Type*} [CommRing K] (i : Fin 2) (P Q : MvPolynomial (Fin 2) K) :
    mvDeriv2 i (P * Q) = mvDeriv2 i P * Q + P * mvDeriv2 i Q := by
  have hmon : ∀ (m₁ m₂ : Fin 2 →₀ ℕ) (c₁ c₂ : K),
      mvDeriv2 i (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂) =
      mvDeriv2 i (MvPolynomial.monomial m₁ c₁) * MvPolynomial.monomial m₂ c₂ +
      MvPolynomial.monomial m₁ c₁ * mvDeriv2 i (MvPolynomial.monomial m₂ c₂) := fun m₁ m₂ c₁ c₂ => by
    rw [MvPolynomial.monomial_mul_monomial, mvDeriv2_monomial, mvDeriv2_monomial, mvDeriv2_monomial]
    by_cases h1 : m₁ i = 0 <;> by_cases h2 : m₂ i = 0
    · simp [h1, h2]
    · have hsub : m₁ + m₂ - Finsupp.single i 1 = m₁ + (m₂ - Finsupp.single i 1) := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, h1]; omega
        · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
                     ite_eq_right (Ne.symm hk), tsub_zero]
      simp only [h1, h2, ↓reduceIte, zero_mul, zero_add, MvPolynomial.monomial_mul_monomial,
                 Finsupp.add_apply, hsub]
      congr 1; ring
    · have hsub : m₁ + m₂ - Finsupp.single i 1 = (m₁ - Finsupp.single i 1) + m₂ := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, h2]; omega
        · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
                     ite_eq_right (Ne.symm hk), tsub_zero]
      simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, MvPolynomial.monomial_mul_monomial,
                 Finsupp.add_apply, hsub]
      congr 1; ring
    · have h12 : m₁ i + m₂ i ≠ 0 := by omega
      have hsub1 : m₁ + m₂ - Finsupp.single i 1 = (m₁ - Finsupp.single i 1) + m₂ := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
                     ite_eq_right (Ne.symm hk), tsub_zero]
      have hsub2 : m₁ + m₂ - Finsupp.single i 1 = m₁ + (m₂ - Finsupp.single i 1) := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
                     ite_eq_right (Ne.symm hk), tsub_zero]
      simp only [Finsupp.add_apply, h1, h2, h12, ↓reduceIte, MvPolynomial.monomial_mul_monomial, ← hsub1, ← hsub2,
                 ← map_add, Nat.cast_add]
      congr 1; ring
  rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
  rw [Finset.sum_mul, mvDeriv2_sum, mvDeriv2_sum, mvDeriv2_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum, mvDeriv2_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₂ _ => hmon m₁ m₂ _ _

/-- Embed `K[x, q]` into `WeylA2 K` (`(a, b) ↦ x^a q^b`) over any commutative ring `K`. -/
def mvXQToWeyl {K : Type*} [CommRing K] : MvPolynomial (Fin 2) K →+* WeylA2 K where
  toFun P := P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ c
  map_zero' := by simp [AddMonoidAlgebra.coeff_zero]
  map_one' := by
    have : (1 : MvPolynomial (Fin 2) K) = MvPolynomial.monomial 0 1 := rfl
    rw [this, MvPolynomial.sum_monomial_eq (by simp)]
    rfl
  map_add' P Q := by
    rw [AddMonoidAlgebra.coeff_add]
    refine Finsupp.sum_add_index' (fun _ => WeylA2Param.single_zero _)
      (fun m a b => WeylA2Param.single_add _ a b)
  map_mul' P Q := by
    have hmon : ∀ (m₁ m₂ : Fin 2 →₀ ℕ) (c₁ c₂ : K),
        (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂).coeff.sum
          (fun m c => WeylA2Param.single (ħ := (1 : K)) ⟨m 0, m 1, 0, 0⟩ c) =
        WeylA2Param.single ⟨m₁ 0, m₁ 1, 0, 0⟩ c₁ * WeylA2Param.single ⟨m₂ 0, m₂ 1, 0, 0⟩ c₂ := by
      intro m₁ m₂ c₁ c₂
      rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.sum_monomial_eq (by simp)]
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2Param.embedInvX_single, WeylA2InvXParam.single_mul_single]
      unfold WeylA2InvXParam.mulMonom WeylA2InvXParam.pbwCoeff Monom4.shift PolyMonom4.toMonom4
      simp [WeylA2InvXParam.smul_single]
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) K),
        (∑ i ∈ s, f i).coeff.sum (fun m c => WeylA2Param.single (ħ := (1 : K)) ⟨m 0, m 1, 0, 0⟩ c) =
        ∑ i ∈ s, (f i).coeff.sum (fun m c => WeylA2Param.single (ħ := (1 : K)) ⟨m 0, m 1, 0, 0⟩ c) := by
      intro ι s f; classical
      induction s using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.coeff_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => WeylA2Param.single_zero _)
          (fun m u v => WeylA2Param.single_add _ u v)
    conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
    conv_rhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
    rw [Finset.sum_mul, hsum, hsum, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [hmon, MvPolynomial.sum_monomial_eq (by simp), MvPolynomial.sum_monomial_eq (by simp)]

private lemma mvXQToWeyl_C {K : Type*} [CommRing K] (c : K) :
    mvXQToWeyl (MvPolynomial.C c) = algebraMap K (WeylA2 K) c := by
  have : (MvPolynomial.C c : MvPolynomial (Fin 2) K) = MvPolynomial.monomial 0 c := rfl
  change (MvPolynomial.monomial 0 c).coeff.sum (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]; rfl

private lemma mvXQToWeyl_X0 {K : Type*} [CommRing K] :
    mvXQToWeyl (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = WeylA2Param.X := by
  have : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  change (MvPolynomial.monomial (Finsupp.single 0 1) 1).coeff.sum
    (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  simp [WeylA2Param.X]

private lemma mvXQToWeyl_X1 {K : Type*} [CommRing K] :
    mvXQToWeyl (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = WeylA2Param.Q := by
  have : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
  change (MvPolynomial.monomial (Finsupp.single 1 1) 1).coeff.sum
    (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  simp [WeylA2Param.Q]

private lemma P_mul_mvXQToWeyl {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    (WeylA2Param.P : WeylA2 K) * mvXQToWeyl f =
    mvXQToWeyl f * WeylA2Param.P + mvXQToWeyl (mvDeriv2 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [mvXQToWeyl_C, mvDeriv2_C, map_zero, add_zero]
    exact (Algebra.commutes a _).symm
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul, ihp, ihq, mvDeriv2_add]; abel
  | mul_X p i ihp =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hPX : (WeylA2Param.P : WeylA2 K) * WeylA2Param.X = WeylA2Param.X * WeylA2Param.P + 1 := by
        simpa using sub_eq_iff_eq_add'.mp (WeylA2Param.bracket_P_X (R := K) (ħ := (1 : K)))
      rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvXQToWeyl_X0, hPX, mul_add, mul_one,
          mvDeriv2_mul, mvDeriv2_X, ite_eq_left rfl, mul_one, map_add, map_mul, mvXQToWeyl_X0,
          ← mul_assoc]
      abel
    · rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvXQToWeyl_X1, WeylA2Param.comm_P_Q,
          mvDeriv2_mul, mvDeriv2_X, ite_eq_right (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
          map_mul, mvXQToWeyl_X1, ← mul_assoc]

private lemma Z_mul_mvXQToWeyl {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    (WeylA2Param.Z : WeylA2 K) * mvXQToWeyl f =
    mvXQToWeyl f * WeylA2Param.Z + mvXQToWeyl (mvDeriv2 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [mvXQToWeyl_C, mvDeriv2_C, map_zero, add_zero]
    exact (Algebra.commutes a _).symm
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul, ihp, ihq, mvDeriv2_add]; abel
  | mul_X p i ihp =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvXQToWeyl_X0, WeylA2Param.comm_Z_X,
          mvDeriv2_mul, mvDeriv2_X, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero,
          map_mul, mvXQToWeyl_X0, ← mul_assoc]
    · have hZQ : (WeylA2Param.Z : WeylA2 K) * WeylA2Param.Q = WeylA2Param.Q * WeylA2Param.Z + 1 := by
        simpa using sub_eq_iff_eq_add'.mp (WeylA2Param.bracket_Z_Q (R := K) (ħ := (1 : K)))
      rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvXQToWeyl_X1, hZQ, mul_add, mul_one,
          mvDeriv2_mul, mvDeriv2_X, ite_eq_left rfl, mul_one, map_add, map_mul, mvXQToWeyl_X1,
          ← mul_assoc]
      abel

private lemma slotPolyXQ_eq_self_of_momDegLe_0 {K : Type*} [CommRing K] (A : WeylA2 K)
    (hA : momDegLe 0 A) : A = mvXQToWeyl (slotPolyXQ 0 0 A) := by
  conv_lhs => rw [WeylA2Param.eq_sum_single A]
  unfold slotPolyXQ Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd0 := hA m hm
  unfold PolyMonom4.momDeg at hd0
  have hcp0 : m.cp = 0 := by omega
  have hdz0 : m.dz = 0 := by omega
  dsimp only
  rw [ite_eq_left ⟨hcp0, hdz0⟩]
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 m.ax + Finsupp.single 1 m.bq
  change _ = (MvPolynomial.monomial e (A.toFinsupp m)).coeff.sum _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  have hm_eq : (⟨e 0, e 1, 0, 0⟩ : PolyMonom4) = m := by
    ext <;> simp [e, hcp0, hdz0]
  rw [hm_eq]

private lemma eq_affine_of_momDegLe_1 {K : Type*} [CommRing K] (A : WeylA2 K)
    (hA : momDegLe 1 A) :
    A = mvXQToWeyl (slotPolyXQ 1 0 A) * WeylA2Param.P +
        mvXQToWeyl (slotPolyXQ 0 1 A) * WeylA2Param.Z +
        mvXQToWeyl (slotPolyXQ 0 0 A) := by
  have hsingleP : ∀ (a b : ℕ) (r : K),
      mvXQToWeyl (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) r) * WeylA2Param.P =
      WeylA2Param.single ⟨a, b, 1, 0⟩ r := fun a b r => by
    change (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) r).coeff.sum _ * _ = _
    rw [MvPolynomial.sum_monomial_eq (by simp)]
    apply WeylA2Param.embedInvX_injective
    rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_P, WeylA2Param.embedInvX_single,
        WeylA2InvXParam.P, WeylA2InvXParam.single_mul_single]
    unfold WeylA2InvXParam.mulMonom
    simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
          WeylA2InvXParam.smul_single]
  have hsingleZ : ∀ (a b : ℕ) (r : K),
      mvXQToWeyl (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) r) * WeylA2Param.Z =
      WeylA2Param.single ⟨a, b, 0, 1⟩ r := fun a b r => by
    change (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) r).coeff.sum _ * _ = _
    rw [MvPolynomial.sum_monomial_eq (by simp)]
    apply WeylA2Param.embedInvX_injective
    rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_Z, WeylA2Param.embedInvX_single,
        WeylA2InvXParam.Z, WeylA2InvXParam.single_mul_single]
    unfold WeylA2InvXParam.mulMonom
    simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
          WeylA2InvXParam.smul_single]
  have hsingle0 : ∀ (a b : ℕ) (r : K),
      mvXQToWeyl (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) r) =
      WeylA2Param.single ⟨a, b, 0, 0⟩ r := fun a b r => by
    change (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) r).coeff.sum _ = _
    rw [MvPolynomial.sum_monomial_eq (by simp)]
    simp
  conv_lhs => rw [WeylA2Param.eq_sum_single A]
  unfold slotPolyXQ Finsupp.sum
  simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd1 := hA m hm
  rcases m with ⟨a, b, c, d⟩
  dsimp only [PolyMonom4.momDeg] at hd1
  have hcases : (c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 0 ∧ d = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [hsingleP]
  · simp [hsingleZ]
  · simp [hsingle0]

private lemma mvXQToWeyl_injective {K : Type*} [CommRing K] :
    Function.Injective (mvXQToWeyl (K := K)) := by
  intro f g hfg
  ext u
  have hc : (mvXQToWeyl f).coeff ⟨u 0, u 1, 0, 0⟩ = (mvXQToWeyl g).coeff ⟨u 0, u 1, 0, 0⟩ :=
    congrArg (fun A : WeylA2 K => A.coeff ⟨u 0, u 1, 0, 0⟩) hfg
  have hval : ∀ P : MvPolynomial (Fin 2) K,
      (mvXQToWeyl P).coeff ⟨u 0, u 1, 0, 0⟩ = P.coeff u := fun P => by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum, WeylA2Param.coeff_sum]
    have hsingle : ∀ v ∈ P.support,
        (mvXQToWeyl (MvPolynomial.monomial v (P.coeff v))).coeff ⟨u 0, u 1, 0, 0⟩ =
        if (⟨v 0, v 1, 0, 0⟩ : PolyMonom4) = ⟨u 0, u 1, 0, 0⟩ then P.coeff v else 0 := fun v _ => by
      change ((MvPolynomial.monomial v (P.coeff v)).coeff.sum fun w r => WeylA2Param.single ⟨w 0, w 1, 0, 0⟩ r).coeff _ = _
      rw [MvPolynomial.sum_monomial_eq (by simp), WeylA2Param.coeff_single]
    rw [Finset.sum_congr rfl hsingle]
    by_cases hu : u ∈ P.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hne; rw [ite_eq_right]
        intro heq; apply hne; simp only [PolyMonom4.mk.injEq] at heq
        ext i; fin_cases i <;> simp [heq.1, heq.2.1]
      · intro h; exact absurd hu h
    · rw [MvPolynomial.notMem_support_iff.mp hu]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [ite_eq_right]
      intro heq; apply hu
      have hvu : v = u := by
        simp only [PolyMonom4.mk.injEq] at heq
        ext i; fin_cases i <;> simp [heq.1, heq.2.1]
      rwa [← hvu]
  rwa [hval, hval] at hc

private lemma bracket_affine_base {K : Type*} [CommRing K]
    (a b c f : MvPolynomial (Fin 2) K) :
    (mvXQToWeyl a * WeylA2Param.P + mvXQToWeyl b * WeylA2Param.Z + mvXQToWeyl c) * mvXQToWeyl f -
    mvXQToWeyl f * (mvXQToWeyl a * WeylA2Param.P + mvXQToWeyl b * WeylA2Param.Z + mvXQToWeyl c) =
    mvXQToWeyl (a * mvDeriv2 0 f + b * mvDeriv2 1 f) := by
  have hP := P_mul_mvXQToWeyl f
  have hZ := Z_mul_mvXQToWeyl f
  have hcomm : ∀ u v : MvPolynomial (Fin 2) K, mvXQToWeyl u * mvXQToWeyl v = mvXQToWeyl v * mvXQToWeyl u :=
    fun u v => by rw [← map_mul, ← map_mul, mul_comm]
  calc (mvXQToWeyl a * WeylA2Param.P + mvXQToWeyl b * WeylA2Param.Z + mvXQToWeyl c) * mvXQToWeyl f -
        mvXQToWeyl f * (mvXQToWeyl a * WeylA2Param.P + mvXQToWeyl b * WeylA2Param.Z + mvXQToWeyl c)
      = (mvXQToWeyl a * (WeylA2Param.P * mvXQToWeyl f) + mvXQToWeyl b * (WeylA2Param.Z * mvXQToWeyl f) +
          mvXQToWeyl c * mvXQToWeyl f) -
        ((mvXQToWeyl f * mvXQToWeyl a) * WeylA2Param.P + (mvXQToWeyl f * mvXQToWeyl b) * WeylA2Param.Z +
          mvXQToWeyl f * mvXQToWeyl c) := by simp only [add_mul, mul_add, mul_assoc]
    _ = mvXQToWeyl a * mvXQToWeyl (mvDeriv2 0 f) + mvXQToWeyl b * mvXQToWeyl (mvDeriv2 1 f) := by
        rw [hP, hZ, hcomm f a, hcomm f b, hcomm f c]
        simp only [mul_add, mul_assoc]
        set t1 := mvXQToWeyl a * (mvXQToWeyl f * WeylA2Param.P)
        set t2 := mvXQToWeyl a * mvXQToWeyl (mvDeriv2 0 f)
        set t3 := mvXQToWeyl b * (mvXQToWeyl f * WeylA2Param.Z)
        set t4 := mvXQToWeyl b * mvXQToWeyl (mvDeriv2 1 f)
        set t5 := mvXQToWeyl c * mvXQToWeyl f
        abel
    _ = mvXQToWeyl (a * mvDeriv2 0 f + b * mvDeriv2 1 f) := by simp only [map_add, map_mul]

/-- **Momentum-Degree Minimality Theorem (`deg_{p,z} ≤ 1` Reduces to `JC₂(K)`):**
    If `φ : WeylA2 K →ₐ[K] WeylA2 K` has `deg_{p,z}(φ X) = deg_{p,z}(φ Q) = 0` and
    `deg_{p,z}(φ P), deg_{p,z}(φ Z) ≤ 1`, then its base coordinate map `(f, g) ∈ K[x, q]²`
    is a 2D Keller map: its Jacobian determinant `∂_x f ∂_q g - ∂_q f ∂_x g` is a **unit** in `K[x, q]`!
    Hence no `(0, 0, 1, 1)` counterexample can exist without first disproving `JC₂(K)` — whereas our
    `dc2CounterexampleEnd K` attains the sharp minimal nonlinear momentum degree `(2, 2, 2, 2)`. -/
theorem linear_momentum_reduces_to_JC2 {K : Type*} [Field K] [CharZero K]
    (φ : WeylA2 K →ₐ[K] WeylA2 K)
    (hX : momDegLe 0 (φ WeylA2Param.X))
    (hQ : momDegLe 0 (φ WeylA2Param.Q))
    (hP : momDegLe 1 (φ WeylA2Param.P))
    (hZ : momDegLe 1 (φ WeylA2Param.Z)) :
    let f := slotPolyXQ 0 0 (φ WeylA2Param.X)
    let g := slotPolyXQ 0 0 (φ WeylA2Param.Q)
    IsUnit (mvDeriv2 0 f * mvDeriv2 1 g - mvDeriv2 1 f * mvDeriv2 0 g) := by
  dsimp only
  set f := slotPolyXQ 0 0 (φ WeylA2Param.X)
  set g := slotPolyXQ 0 0 (φ WeylA2Param.Q)
  set aP := slotPolyXQ 1 0 (φ WeylA2Param.P)
  set bP := slotPolyXQ 0 1 (φ WeylA2Param.P)
  set cP := slotPolyXQ 0 0 (φ WeylA2Param.P)
  set aZ := slotPolyXQ 1 0 (φ WeylA2Param.Z)
  set bZ := slotPolyXQ 0 1 (φ WeylA2Param.Z)
  set cZ := slotPolyXQ 0 0 (φ WeylA2Param.Z)
  have hfX : φ WeylA2Param.X = mvXQToWeyl f := slotPolyXQ_eq_self_of_momDegLe_0 _ hX
  have hgQ : φ WeylA2Param.Q = mvXQToWeyl g := slotPolyXQ_eq_self_of_momDegLe_0 _ hQ
  have hPeq : φ WeylA2Param.P = mvXQToWeyl aP * WeylA2Param.P + mvXQToWeyl bP * WeylA2Param.Z + mvXQToWeyl cP :=
    eq_affine_of_momDegLe_1 _ hP
  have hZeq : φ WeylA2Param.Z = mvXQToWeyl aZ * WeylA2Param.P + mvXQToWeyl bZ * WeylA2Param.Z + mvXQToWeyl cZ :=
    eq_affine_of_momDegLe_1 _ hZ
  have hPX : aP * mvDeriv2 0 f + bP * mvDeriv2 1 f = 1 := by
    apply mvXQToWeyl_injective
    rw [← bracket_affine_base aP bP cP f, ← hPeq, ← hfX, ← map_mul, ← map_mul, ← map_sub,
        WeylA2Param.bracket_P_X, map_one, map_one, map_one]
  have hPQ : aP * mvDeriv2 0 g + bP * mvDeriv2 1 g = 0 := by
    apply mvXQToWeyl_injective
    rw [← bracket_affine_base aP bP cP g, ← hPeq, ← hgQ, ← map_mul, ← map_mul, ← map_sub,
        WeylA2Param.comm_P_Q, sub_self, map_zero, map_zero]
  have hZX : aZ * mvDeriv2 0 f + bZ * mvDeriv2 1 f = 0 := by
    apply mvXQToWeyl_injective
    rw [← bracket_affine_base aZ bZ cZ f, ← hZeq, ← hfX, ← map_mul, ← map_mul, ← map_sub,
        WeylA2Param.comm_Z_X, sub_self, map_zero, map_zero]
  have hZQ : aZ * mvDeriv2 0 g + bZ * mvDeriv2 1 g = 1 := by
    apply mvXQToWeyl_injective
    rw [← bracket_affine_base aZ bZ cZ g, ← hZeq, ← hgQ, ← map_mul, ← map_mul, ← map_sub,
        WeylA2Param.bracket_Z_Q, map_one, map_one, map_one]
  refine IsUnit.of_mul_eq_one (aP * bZ - bP * aZ) ?_
  calc (mvDeriv2 0 f * mvDeriv2 1 g - mvDeriv2 1 f * mvDeriv2 0 g) * (aP * bZ - bP * aZ)
      = (aP * mvDeriv2 0 f + bP * mvDeriv2 1 f) * (aZ * mvDeriv2 0 g + bZ * mvDeriv2 1 g) -
        (aP * mvDeriv2 0 g + bP * mvDeriv2 1 g) * (aZ * mvDeriv2 0 f + bZ * mvDeriv2 1 f) := by ring
    _ = 1 := by rw [hPX, hZQ, hPQ, hZX]; ring

end

end MomentumDegreeMinimality

end DC2Minimal.PBW
