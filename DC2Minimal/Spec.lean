module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Canonical Statement Definitions for `DC2Minimal`

This module contains the exact canonical mathematical definitions shared between
the statements and proofs (importing only Mathlib):

- The parameterized second Weyl algebra `WeylA2Param R ħ = A₂(R; ħ)`, the canonical
  second Weyl algebra `WeylA2 K = A₂(K)`, the all-orders formal-`ħ` algebra
  `WeylA2Formal K = A₂(K[ħ])`, and the single-variable Ore localization
  `WeylA2InvX K = A₂(K)[x⁻¹]`, defined via their textbook universal presentations
  `RingQuot` of `FreeAlgebra`.
- The canonical conjecture statements `DixmierConjecture2 K`, `JacobianConjecture4 K`,
  and `PoissonConjecture2 K`.
- The PBW normal-ordering evaluation map `pbwEval` and bivariate derivative `mvDeriv2`
  for complexity and momentum-degree sharpness statements.
-/

namespace DC2Minimal

universe u v

/-! ### Second Weyl Algebra `A₂(R; ħ)` and Ore Localization `A₂(R; ħ)[x⁻¹]` -/

/-- The four canonical generators `x, q, p, z` of the second Weyl algebra `A₂`. -/
inductive WeylGen : Type
  | X | Q | P | Z
  deriving DecidableEq

/-- Defining relations of the parameterized second Weyl algebra `A₂(R; ħ)`:
    `[p, x] = ħ`, `[z, q] = ħ`, and all other four generator commutators `0`. -/
inductive WeylRel (R : Type u) [CommRing R] (ħ : R) :
    FreeAlgebra R WeylGen → FreeAlgebra R WeylGen → Prop
  | bracket_P_X :
      WeylRel R ħ
        (FreeAlgebra.ι R .P * FreeAlgebra.ι R .X - FreeAlgebra.ι R .X * FreeAlgebra.ι R .P)
        (algebraMap R (FreeAlgebra R WeylGen) ħ)
  | bracket_Z_Q :
      WeylRel R ħ
        (FreeAlgebra.ι R .Z * FreeAlgebra.ι R .Q - FreeAlgebra.ι R .Q * FreeAlgebra.ι R .Z)
        (algebraMap R (FreeAlgebra R WeylGen) ħ)
  | comm_X_Q :
      WeylRel R ħ
        (FreeAlgebra.ι R .X * FreeAlgebra.ι R .Q)
        (FreeAlgebra.ι R .Q * FreeAlgebra.ι R .X)
  | comm_P_Z :
      WeylRel R ħ
        (FreeAlgebra.ι R .P * FreeAlgebra.ι R .Z)
        (FreeAlgebra.ι R .Z * FreeAlgebra.ι R .P)
  | comm_P_Q :
      WeylRel R ħ
        (FreeAlgebra.ι R .P * FreeAlgebra.ι R .Q)
        (FreeAlgebra.ι R .Q * FreeAlgebra.ι R .P)
  | comm_Z_X :
      WeylRel R ħ
        (FreeAlgebra.ι R .Z * FreeAlgebra.ι R .X)
        (FreeAlgebra.ι R .X * FreeAlgebra.ι R .Z)

/-- The parameterized second Weyl algebra `A₂(R; ħ)` presented by generators and relations. -/
abbrev WeylA2Param (R : Type u) [CommRing R] (ħ : R) : Type u :=
  RingQuot (WeylRel R ħ)

/-- The canonical second Weyl algebra `A₂(K)` (`ħ = 1`). -/
abbrev WeylA2 (K : Type u) [CommRing K] : Type u :=
  WeylA2Param K (1 : K)

/-- The all-orders formal-`ħ` second Weyl algebra `A₂(K[ħ])`. -/
abbrev WeylA2Formal (K : Type u) [CommRing K] : Type u :=
  WeylA2Param (Polynomial K) Polynomial.X

namespace WeylA2Param

/-- Canonical generator `x` of `A₂(R; ħ)`. -/
noncomputable def X {R : Type u} [CommRing R] {ħ : R} : WeylA2Param R ħ :=
  RingQuot.mkAlgHom R (WeylRel R ħ) (FreeAlgebra.ι R .X)

/-- Canonical generator `q` of `A₂(R; ħ)`. -/
noncomputable def Q {R : Type u} [CommRing R] {ħ : R} : WeylA2Param R ħ :=
  RingQuot.mkAlgHom R (WeylRel R ħ) (FreeAlgebra.ι R .Q)

/-- Canonical generator `p` of `A₂(R; ħ)`. -/
noncomputable def P {R : Type u} [CommRing R] {ħ : R} : WeylA2Param R ħ :=
  RingQuot.mkAlgHom R (WeylRel R ħ) (FreeAlgebra.ι R .P)

/-- Canonical generator `z` of `A₂(R; ħ)`. -/
noncomputable def Z {R : Type u} [CommRing R] {ħ : R} : WeylA2Param R ħ :=
  RingQuot.mkAlgHom R (WeylRel R ħ) (FreeAlgebra.ι R .Z)

end WeylA2Param

/-- Generators `x, x⁻¹, q, p, z` of the single-variable Ore localization `A₂(R; ħ)[x⁻¹]`. -/
inductive WeylInvXGen : Type
  | X | Xinv | Q | P | Z
  deriving DecidableEq

/-- Defining relations of the localized second Weyl algebra `A₂(R; ħ)[x⁻¹]`. -/
inductive WeylInvXRel (R : Type u) [CommRing R] (ħ : R) :
    FreeAlgebra R WeylInvXGen → FreeAlgebra R WeylInvXGen → Prop
  | bracket_P_X :
      WeylInvXRel R ħ
        (FreeAlgebra.ι R .P * FreeAlgebra.ι R .X - FreeAlgebra.ι R .X * FreeAlgebra.ι R .P)
        (algebraMap R (FreeAlgebra R WeylInvXGen) ħ)
  | bracket_Z_Q :
      WeylInvXRel R ħ
        (FreeAlgebra.ι R .Z * FreeAlgebra.ι R .Q - FreeAlgebra.ι R .Q * FreeAlgebra.ι R .Z)
        (algebraMap R (FreeAlgebra R WeylInvXGen) ħ)
  | comm_X_Q :
      WeylInvXRel R ħ
        (FreeAlgebra.ι R .X * FreeAlgebra.ι R .Q)
        (FreeAlgebra.ι R .Q * FreeAlgebra.ι R .X)
  | comm_P_Z :
      WeylInvXRel R ħ
        (FreeAlgebra.ι R .P * FreeAlgebra.ι R .Z)
        (FreeAlgebra.ι R .Z * FreeAlgebra.ι R .P)
  | comm_P_Q :
      WeylInvXRel R ħ
        (FreeAlgebra.ι R .P * FreeAlgebra.ι R .Q)
        (FreeAlgebra.ι R .Q * FreeAlgebra.ι R .P)
  | comm_Z_X :
      WeylInvXRel R ħ
        (FreeAlgebra.ι R .Z * FreeAlgebra.ι R .X)
        (FreeAlgebra.ι R .X * FreeAlgebra.ι R .Z)
  | mul_X_Xinv :
      WeylInvXRel R ħ
        (FreeAlgebra.ι R .X * FreeAlgebra.ι R .Xinv) 1
  | mul_Xinv_X :
      WeylInvXRel R ħ
        (FreeAlgebra.ι R .Xinv * FreeAlgebra.ι R .X) 1

/-- The localized second Weyl algebra `A₂(R; ħ)[x⁻¹]`. -/
abbrev WeylA2InvXParam (R : Type u) [CommRing R] (ħ : R) : Type u :=
  RingQuot (WeylInvXRel R ħ)

/-- The canonical localized second Weyl algebra `A₂(K)[x⁻¹]` (`ħ = 1`). -/
abbrev WeylA2InvX (K : Type u) [CommRing K] : Type u :=
  WeylA2InvXParam K (1 : K)

namespace WeylA2InvXParam

/-- Canonical generator `x` of `A₂(R; ħ)[x⁻¹]`. -/
noncomputable def X {R : Type u} [CommRing R] {ħ : R} : WeylA2InvXParam R ħ :=
  RingQuot.mkAlgHom R (WeylInvXRel R ħ) (FreeAlgebra.ι R .X)

/-- Canonical generator `x⁻¹` of `A₂(R; ħ)[x⁻¹]`. -/
noncomputable def Xinv {R : Type u} [CommRing R] {ħ : R} : WeylA2InvXParam R ħ :=
  RingQuot.mkAlgHom R (WeylInvXRel R ħ) (FreeAlgebra.ι R .Xinv)

/-- Canonical generator `q` of `A₂(R; ħ)[x⁻¹]`. -/
noncomputable def Q {R : Type u} [CommRing R] {ħ : R} : WeylA2InvXParam R ħ :=
  RingQuot.mkAlgHom R (WeylInvXRel R ħ) (FreeAlgebra.ι R .Q)

/-- Canonical generator `p` of `A₂(R; ħ)[x⁻¹]`. -/
noncomputable def P {R : Type u} [CommRing R] {ħ : R} : WeylA2InvXParam R ħ :=
  RingQuot.mkAlgHom R (WeylInvXRel R ħ) (FreeAlgebra.ι R .P)

/-- Canonical generator `z` of `A₂(R; ħ)[x⁻¹]`. -/
noncomputable def Z {R : Type u} [CommRing R] {ħ : R} : WeylA2InvXParam R ħ :=
  RingQuot.mkAlgHom R (WeylInvXRel R ħ) (FreeAlgebra.ι R .Z)

end WeylA2InvXParam

/-- Canonical localization homomorphism `A₂(R; ħ) →ₐ[R] A₂(R; ħ)[x⁻¹]`. -/
noncomputable def embedInvX {R : Type u} [CommRing R] {ħ : R} :
    WeylA2Param R ħ →ₐ[R] WeylA2InvXParam R ħ :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun
        | .X => WeylA2InvXParam.X
        | .Q => WeylA2InvXParam.Q
        | .P => WeylA2InvXParam.P
        | .Z => WeylA2InvXParam.Z),
      fun _ _ h => by
        cases h with
        | bracket_P_X =>
          simpa [WeylA2InvXParam.P, WeylA2InvXParam.X] using
            RingQuot.mkAlgHom_rel R (WeylInvXRel.bracket_P_X (R := R) (ħ := ħ))
        | bracket_Z_Q =>
          simpa [WeylA2InvXParam.Z, WeylA2InvXParam.Q] using
            RingQuot.mkAlgHom_rel R (WeylInvXRel.bracket_Z_Q (R := R) (ħ := ħ))
        | comm_X_Q =>
          simpa [WeylA2InvXParam.X, WeylA2InvXParam.Q] using
            RingQuot.mkAlgHom_rel R (WeylInvXRel.comm_X_Q (R := R) (ħ := ħ))
        | comm_P_Z =>
          simpa [WeylA2InvXParam.P, WeylA2InvXParam.Z] using
            RingQuot.mkAlgHom_rel R (WeylInvXRel.comm_P_Z (R := R) (ħ := ħ))
        | comm_P_Q =>
          simpa [WeylA2InvXParam.P, WeylA2InvXParam.Q] using
            RingQuot.mkAlgHom_rel R (WeylInvXRel.comm_P_Q (R := R) (ħ := ħ))
        | comm_Z_X =>
          simpa [WeylA2InvXParam.Z, WeylA2InvXParam.X] using
            RingQuot.mkAlgHom_rel R (WeylInvXRel.comm_Z_X (R := R) (ħ := ħ))⟩

/-- Canonical specialization `A₂(K[ħ]) →+* A₂(K)` evaluating `ħ ↦ 1`. -/
noncomputable def evalFormalAtOne (K : Type u) [CommRing K] :
    WeylA2Formal K →+* WeylA2 K :=
  letI : Algebra (Polynomial K) (WeylA2 K) :=
    { algebraMap := (algebraMap K (WeylA2 K)).comp (Polynomial.evalRingHom (1 : K))
      smul := fun p a => algebraMap K (WeylA2 K) (p.eval 1) * a
      commutes' := fun p a => Algebra.commutes (p.eval 1) a
      smul_def' := fun _ _ => rfl }
  (RingQuot.liftAlgHom (Polynomial K)
    ⟨FreeAlgebra.lift (Polynomial K) (fun
        | .X => (WeylA2Param.X : WeylA2 K)
        | .Q => (WeylA2Param.Q : WeylA2 K)
        | .P => (WeylA2Param.P : WeylA2 K)
        | .Z => (WeylA2Param.Z : WeylA2 K)),
      fun _ _ h => by
        cases h with
        | bracket_P_X =>
          have h1 : (algebraMap (Polynomial K) (WeylA2 K)) Polynomial.X = (1 : WeylA2 K) := by
            change algebraMap K (WeylA2 K) (Polynomial.eval (1 : K) Polynomial.X) = 1
            simp
          simpa [WeylA2Param.P, WeylA2Param.X, h1] using
            RingQuot.mkAlgHom_rel K (WeylRel.bracket_P_X (R := K) (ħ := (1 : K)))
        | bracket_Z_Q =>
          have h1 : (algebraMap (Polynomial K) (WeylA2 K)) Polynomial.X = (1 : WeylA2 K) := by
            change algebraMap K (WeylA2 K) (Polynomial.eval (1 : K) Polynomial.X) = 1
            simp
          simpa [WeylA2Param.Z, WeylA2Param.Q, h1] using
            RingQuot.mkAlgHom_rel K (WeylRel.bracket_Z_Q (R := K) (ħ := (1 : K)))
        | comm_X_Q =>
          simpa [WeylA2Param.X, WeylA2Param.Q] using
            RingQuot.mkAlgHom_rel K (WeylRel.comm_X_Q (R := K) (ħ := (1 : K)))
        | comm_P_Z =>
          simpa [WeylA2Param.P, WeylA2Param.Z] using
            RingQuot.mkAlgHom_rel K (WeylRel.comm_P_Z (R := K) (ħ := (1 : K)))
        | comm_P_Q =>
          simpa [WeylA2Param.P, WeylA2Param.Q] using
            RingQuot.mkAlgHom_rel K (WeylRel.comm_P_Q (R := K) (ħ := (1 : K)))
        | comm_Z_X =>
          simpa [WeylA2Param.Z, WeylA2Param.X] using
            RingQuot.mkAlgHom_rel K (WeylRel.comm_Z_X (R := K) (ħ := (1 : K)))⟩).toRingHom

/-! ### PBW Normal Ordering, Classical Calculus, and Canonical Conjectures -/

/-- Nonnegative PBW monomial exponent `(a, b, c, d) ∈ ℕ⁴` representing `x^a q^b p^c z^d`. -/
@[ext]
structure PolyMonom4 where
  ax : ℕ
  bq : ℕ
  cp : ℕ
  dz : ℕ
  deriving DecidableEq

/-- Momentum / differential order `c + d` of a PBW monomial `x^a q^b p^c z^d`. -/
def PolyMonom4.momDeg (m : PolyMonom4) : ℕ := m.cp + m.dz

/-- Total PBW degree `a + b + c + d` of a PBW monomial `x^a q^b p^c z^d`. -/
def PolyMonom4.totalDeg (m : PolyMonom4) : ℕ := m.ax + m.bq + m.cp + m.dz

/-- Evaluation of a finitely supported PBW coefficient table `PolyMonom4 →₀ K` inside `A₂(K)`. -/
noncomputable def pbwEval {K : Type u} [CommRing K] (c : PolyMonom4 →₀ K) : WeylA2 K :=
  c.sum fun m r =>
    algebraMap K (WeylA2 K) r *
      WeylA2Param.X ^ m.ax * WeylA2Param.Q ^ m.bq * WeylA2Param.P ^ m.cp * WeylA2Param.Z ^ m.dz

/-- Canonical statement of the two-dimensional Dixmier Conjecture `DC₂(K)`:
    every `K`-algebra endomorphism of `A₂(K)` is surjective (equivalently, an automorphism). -/
def DixmierConjecture2 (K : Type u) [Field K] [CharZero K] : Prop :=
  ∀ φ : WeylA2 K →ₐ[K] WeylA2 K, Function.Surjective φ

/-- Formal partial derivative on `MvPolynomial (Fin 4) R` (`0 = x`, `1 = q`, `2 = p`, `3 = z`). -/
noncomputable def mvDeriv4 {R : Type u} [CommRing R] (i : Fin 4)
    (P : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 4) R :=
  ∑ m ∈ P.support,
    if m i = 0 then 0
    else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : R) * P.coeff m)

/-- The 4×4 Jacobian matrix of a polynomial endomorphism `F : Fin 4 → MvPolynomial (Fin 4) R`. -/
noncomputable def jacMatrix {R : Type u} [CommRing R]
    (F : Fin 4 → MvPolynomial (Fin 4) R) : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  Matrix.of fun i j => mvDeriv4 j (F i)

/-- Canonical rank-two Poisson bracket
    `{F, G} = (∂_p F ∂_x G - ∂_x F ∂_p G) + (∂_z F ∂_q G - ∂_q F ∂_z G)`. -/
noncomputable def poissonBracket {R : Type u} [CommRing R]
    (F G : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 4) R :=
  (mvDeriv4 2 F * mvDeriv4 0 G - mvDeriv4 0 F * mvDeriv4 2 G) +
  (mvDeriv4 3 F * mvDeriv4 1 G - mvDeriv4 1 F * mvDeriv4 3 G)

/-- Canonical statement of the four-variable Jacobian Conjecture `JC₄(K)`. -/
def JacobianConjecture4 (K : Type u) [Field K] [CharZero K] : Prop :=
  ∀ F : Fin 4 → MvPolynomial (Fin 4) K, (jacMatrix F).det = 1 →
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      ∀ i : Fin 4, MvPolynomial.aeval F (G i) = MvPolynomial.X i

/-- Canonical statement of the rank-two Poisson Conjecture `PC₂(K)`. -/
def PoissonConjecture2 (K : Type u) [Field K] [CharZero K] : Prop :=
  ∀ F : Fin 4 → MvPolynomial (Fin 4) K,
    (poissonBracket (F 2) (F 0) = 1 ∧ poissonBracket (F 3) (F 1) = 1 ∧
     poissonBracket (F 0) (F 1) = 0 ∧ poissonBracket (F 2) (F 3) = 0 ∧
     poissonBracket (F 2) (F 1) = 0 ∧ poissonBracket (F 3) (F 0) = 0) →
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      ∀ i : Fin 4, MvPolynomial.aeval F (G i) = MvPolynomial.X i

/-- Formal partial derivative on `MvPolynomial (Fin 2) K` (`0 = x`, `1 = q`). -/
noncomputable def mvDeriv2 {K : Type u} [CommRing K] (i : Fin 2)
    (P : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ∑ m ∈ P.support,
    if m i = 0 then 0
    else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : K) * P.coeff m)

/-- Canonical embedding `K[x, q] → A₂(K)` sending `X 0 ↦ x` and `X 1 ↦ q`. -/
noncomputable def mvXQToWeyl {K : Type u} [CommRing K]
    (P : MvPolynomial (Fin 2) K) : WeylA2 K :=
  ∑ m ∈ P.support,
    algebraMap K (WeylA2 K) (P.coeff m) * WeylA2Param.X ^ (m 0) * WeylA2Param.Q ^ (m 1)

end DC2Minimal
