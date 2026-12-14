module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Canonical Second Weyl Algebra `A₂(K)`, Ore Localization `A₂(K)[x⁻¹]`, and Kronecker Verification Engine

This module provides a completely self-contained, zero-axiom-extension Lean 4.27 construction of:

1. **Parameterized Second Weyl Algebra `WeylA2Param R ħ` & Ore Localization `WeylA2InvXParam R ħ`:**
   - `WeylA2 K := WeylA2Param K (1 : K)`: the **canonical** polynomial second Weyl algebra `A₂(K)`
     over any commutative ring/field `K`, with strictly nonnegative PBW basis
     `{x^a q^b p^c z^d : a, b, c, d ∈ ℕ}` and canonical commutation relations
     `[P, X] = 1`, `[Z, Q] = 1`, and all other four generator commutators `0`.
   - `WeylA2Formal K := WeylA2Param (Polynomial K) Polynomial.X`: the all-orders formal-`ħ`
     polynomial deformation `A₂(K[ħ])` with `[P, X] = ħ`, `[Z, Q] = ħ`.
   - `WeylA2InvX K := WeylA2InvXParam K (1 : K)`: the single-variable Ore localization `A₂(K)[x⁻¹]`
     with PBW basis `{x^a q^b p^c z^d : a ∈ ℤ, b, c, d ∈ ℕ}` and invertible `X`.
   - Full associative `Ring` and `Algebra R` instances proved via the falling-factorial
     Chu–Vandermonde identity and a faithful representation on `(ℤ × ℤ) →₀ Polynomial ℤ`.
   - Universal properties `liftWeylA2Param`, `liftWeylA2`, `liftWeylA2InvX`, functorial base change
     `mapBaseHom`, automatic injectivity `weylA2_hom_injective` over every `[Field K] [CharZero K]`,
     and the exact canonical statement `DixmierConjecture2 K`.
2. **Non-Surjectivity & Skew-Field Non-Birationality Core:**
   - `not_surjective_of_localized_involution` and `skewField_not_surjective_of_involution`, proving
     that any endomorphism `φ : WeylA2 K →ₐ[K] WeylA2 K` whose image in `A₂(K)[x⁻¹]` is fixed by an
     involution `τ` sending `X ↦ -X` is non-surjective and non-birational in every skew-field
     extension `Frac(A₂(K))`.
3. **Kronecker Ring-Homomorphism Verification Engine (ZERO `native_decide`):**
   - Pure mathematical theorem `mvPoly2_eq_zero_of_eval_eq_zero`: a bivariate integer polynomial
     `P ∈ ℤ[x, q]` with `deg_q P ≤ Dq` and `|coeff m P| < M` vanishes identically if and only if
     `P((2M)^(Dq + 1), 2M) = 0`.
   - Exact closed-form sound bridges for `QuadOp` (order-2 differential operators) commutators
     and localized involution `tildeTau` identities in `WeylA2Param ℤ ħ` and `WeylA2InvX ℚ`.

Prior Art Acknowledgment:
  The first disproof of `DC₂(K)` was published by Daniil Kiselev on Dec 6, 2026
  (`doi:10.5281/zenodo.24897505`, `github.com/DaniilKi/a2-weyl-self-embedding`; differential orders
  `(0, 4, 6, 10)`, max total degree `68`, `6,977` PBW terms). This formalization establishes an
  independent contracted cuspidal Legendrian counterexample achieving the sharp minimal nonlinear
  momentum degree `deg_{p,z} = (2, 2, 2, 2)`, max total degree `32`, `2,032` PBW terms over `ℚ`,
  an exact all-orders `ħ`-polynomial deformation, and a localized order-2 involution proof.
-/

namespace DC2Minimal.PBW

/-! ### Section 1: Falling Factorials and Chu–Vandermonde Identity -/

/-- Falling factorial `a (a - 1) ⋯ (a - k + 1)` for `a : ℤ`, `k : ℕ`. -/
def fallingFact (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => (a - (k : ℤ)) * fallingFact a k

@[simp] lemma fallingFact_zero (a : ℤ) : fallingFact a 0 = 1 := rfl

lemma fallingFact_succ (a : ℤ) (k : ℕ) :
    fallingFact a (k + 1) = (a - (k : ℤ)) * fallingFact a k := rfl

lemma fallingFact_zero_base : ∀ k : ℕ, 0 < k → fallingFact 0 k = 0
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp [fallingFact]
  | k + 2, _ => by
      rw [fallingFact_succ, fallingFact_zero_base (k + 1) (Nat.succ_pos k), mul_zero]

lemma fallingFact_add (a : ℤ) (m : ℕ) :
    ∀ n : ℕ, fallingFact a (m + n) = fallingFact a m * fallingFact (a - (m : ℤ)) n
  | 0 => by simp [fallingFact]
  | n + 1 => by
      rw [← Nat.add_assoc, fallingFact_succ, fallingFact_succ, fallingFact_add a m n]
      push_cast
      ring

lemma fallingFact_nat_eq_zero_of_lt : ∀ (n k : ℕ), n < k → fallingFact (n : ℤ) k = 0
  | n, 0, h => absurd h (Nat.not_lt_zero n)
  | n, k + 1, h => by
      rw [fallingFact_succ]
      by_cases hnk : n = k
      · subst hnk; simp
      · have hlt : n < k := by omega
        rw [fallingFact_nat_eq_zero_of_lt n k hlt, mul_zero]

lemma fallingFact_nat_self : ∀ n : ℕ, fallingFact (n : ℤ) n = (Nat.factorial n : ℤ)
  | 0 => rfl
  | n + 1 => by
      have h := fallingFact_add ((n + 1 : ℕ) : ℤ) 1 n
      rw [Nat.add_comm 1 n] at h
      rw [h]
      have h1 : fallingFact ((n + 1 : ℕ) : ℤ) 1 = ((n + 1 : ℕ) : ℤ) := by simp [fallingFact]
      have h2 : ((n + 1 : ℕ) : ℤ) - (1 : ℕ) = (n : ℤ) := by push_cast; ring
      rw [h1, h2, fallingFact_nat_self n, Nat.factorial_succ]
      push_cast
      ring

lemma fallingFact_nat_self_ne_zero (n : ℕ) : fallingFact (n : ℤ) n ≠ 0 := by
  rw [fallingFact_nat_self]
  exact_mod_cast Nat.factorial_ne_zero n

/-- Falling-factorial Chu–Vandermonde identity:
    `∑_{k=0}^c C(c, k) (a)_k (b)_{c-k} = (a + b)_c`. -/
theorem fallingFact_chu_vandermonde (a b : ℤ) :
    ∀ c : ℕ,
      ∑ k ∈ Finset.range (c + 1),
        (Nat.choose c k : ℤ) * fallingFact a k * fallingFact b (c - k) =
      fallingFact (a + b) c
  | 0 => by simp [fallingFact]
  | c + 1 => by
      rw [fallingFact_succ, ← fallingFact_chu_vandermonde a b c, Finset.mul_sum]
      have hsplit :
          ∑ k ∈ Finset.range (c + 1),
            (a + b - (c : ℤ)) *
              ((Nat.choose c k : ℤ) * fallingFact a k * fallingFact b (c - k)) =
          (∑ k ∈ Finset.range (c + 1),
            (Nat.choose c k : ℤ) * fallingFact a (k + 1) * fallingFact b (c - k)) +
          (∑ k ∈ Finset.range (c + 1),
            (Nat.choose c k : ℤ) * fallingFact a k * fallingFact b (c - k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkc : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hcast : ((c - k : ℕ) : ℤ) = (c : ℤ) - (k : ℤ) := Nat.cast_sub hkc
        rw [fallingFact_succ a k, fallingFact_succ b (c - k), hcast]
        ring
      rw [hsplit, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, fallingFact_zero, Nat.sub_zero]
      have hpascal :
          ∑ k ∈ Finset.range (c + 1),
            (Nat.choose (c + 1) (k + 1) : ℤ) * fallingFact a (k + 1) *
              fallingFact b (c + 1 - (k + 1)) =
          (∑ k ∈ Finset.range (c + 1),
            (Nat.choose c k : ℤ) * fallingFact a (k + 1) * fallingFact b (c - k)) +
          (∑ k ∈ Finset.range (c + 1),
            (Nat.choose c (k + 1) : ℤ) * fallingFact a (k + 1) * fallingFact b (c - k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
        push_cast
        ring
      rw [hpascal]
      have hreindex :
          (∑ k ∈ Finset.range (c + 1),
            (Nat.choose c (k + 1) : ℤ) * fallingFact a (k + 1) * fallingFact b (c - k)) +
          fallingFact b (c + 1) =
          ∑ k ∈ Finset.range (c + 1),
            (Nat.choose c k : ℤ) * fallingFact a k * fallingFact b (c - k + 1) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self c)]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, fallingFact_zero, Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkc : k < c := Finset.mem_range.mp hk
        have hsub : c - (k + 1) + 1 = c - k := by omega
        rw [hsub]
      linarith

/-! ### Section 2: Localized Second Weyl Algebra `WeylA2InvXParam R ħ := A₂(R; ħ)[x⁻¹]` -/

/-- PBW basis monomial `x^a q^b p^c z^d` in `A₂(R; ħ)[x⁻¹]` (`a ∈ ℤ`, `b, c, d ∈ ℕ`). -/
@[ext]
structure Monom4 where
  ax : ℤ
  bq : ℕ
  cp : ℕ
  dz : ℕ
  deriving DecidableEq, Repr

namespace Monom4

def one : Monom4 := ⟨0, 0, 0, 0⟩

def shift (m₁ m₂ : Monom4) (k l : ℕ) : Monom4 :=
  { ax := m₁.ax + m₂.ax - (k : ℤ)
    bq := m₁.bq + (m₂.bq - l)
    cp := m₁.cp - k + m₂.cp
    dz := m₁.dz - l + m₂.dz }

end Monom4

/-- Parameterized single-variable Ore localization `A₂(R; ħ)[x⁻¹]` with `[P, X] = ħ`, `[Z, Q] = ħ`. -/
structure WeylA2InvXParam (R : Type*) [CommRing R] (ħ : R) where
  toFinsupp : Monom4 →₀ R

namespace WeylA2InvXParam

noncomputable section

section Additive

variable {R : Type*} [CommRing R] {ħ : R}

@[ext]
theorem ext {A B : WeylA2InvXParam R ħ} (h : ∀ m, A.toFinsupp m = B.toFinsupp m) : A = B := by
  cases A; cases B; congr 1; ext m; exact h m

def coeff (A : WeylA2InvXParam R ħ) (m : Monom4) : R := A.toFinsupp m

def single (m : Monom4) (r : R) : WeylA2InvXParam R ħ := ⟨Finsupp.single m r⟩

@[simp] lemma toFinsupp_single (m : Monom4) (r : R) :
    (single (ħ := ħ) m r).toFinsupp = Finsupp.single m r := rfl

@[simp] lemma coeff_single (m m' : Monom4) (r : R) :
    (single (ħ := ħ) m r).coeff m' = if m = m' then r else 0 := by
  unfold coeff single; exact Finsupp.single_apply

@[simp] lemma coeff_single_self (m : Monom4) (r : R) :
    (single (ħ := ħ) m r).coeff m = r := by
  simp [coeff_single]

instance : Zero (WeylA2InvXParam R ħ) := ⟨⟨0⟩⟩
instance : Add (WeylA2InvXParam R ħ) := ⟨fun A B => ⟨A.toFinsupp + B.toFinsupp⟩⟩
instance : Neg (WeylA2InvXParam R ħ) := ⟨fun A => ⟨-A.toFinsupp⟩⟩
instance : Sub (WeylA2InvXParam R ħ) := ⟨fun A B => ⟨A.toFinsupp - B.toFinsupp⟩⟩

instance : AddCommGroup (WeylA2InvXParam R ħ) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  add_assoc a b c := by ext m; exact add_assoc _ _ _
  zero_add a := by ext m; exact zero_add _
  add_zero a := by ext m; exact add_zero _
  neg_add_cancel a := by ext m; exact neg_add_cancel _
  add_comm a b := by ext m; exact add_comm _ _
  sub_eq_add_neg a b := by ext m; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module R (WeylA2InvXParam R ħ) where
  smul r A := ⟨r • A.toFinsupp⟩
  one_smul a := by ext m; change ((1 : R) • a.toFinsupp) m = a.toFinsupp m; simp
  mul_smul r s a := by
    ext m; change ((r * s) • a.toFinsupp) m = (r • (s • a.toFinsupp)) m; simp [mul_smul]
  smul_zero r := by ext m; change (r • (0 : Monom4 →₀ R)) m = (0 : Monom4 →₀ R) m; simp
  smul_add r a b := by
    ext m; change (r • (a.toFinsupp + b.toFinsupp)) m = (r • a.toFinsupp + r • b.toFinsupp) m
    simp [smul_add]
  add_smul r s a := by
    ext m; change ((r + s) • a.toFinsupp) m = (r • a.toFinsupp + s • a.toFinsupp) m
    simp [add_smul]
  zero_smul a := by ext m; change ((0 : R) • a.toFinsupp) m = (0 : Monom4 →₀ R) m; simp

@[simp] lemma toFinsupp_zero : (0 : WeylA2InvXParam R ħ).toFinsupp = 0 := rfl
@[simp] lemma toFinsupp_add (A B : WeylA2InvXParam R ħ) :
    (A + B).toFinsupp = A.toFinsupp + B.toFinsupp := rfl
@[simp] lemma toFinsupp_neg (A : WeylA2InvXParam R ħ) : (-A).toFinsupp = -A.toFinsupp := rfl
@[simp] lemma toFinsupp_sub (A B : WeylA2InvXParam R ħ) :
    (A - B).toFinsupp = A.toFinsupp - B.toFinsupp := rfl
@[simp] lemma toFinsupp_smul (r : R) (A : WeylA2InvXParam R ħ) :
    (r • A).toFinsupp = r • A.toFinsupp := rfl

@[simp] lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → WeylA2InvXParam R ħ) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma coeff_zero (m : Monom4) : (0 : WeylA2InvXParam R ħ).coeff m = 0 := rfl
@[simp] lemma coeff_add (A B : WeylA2InvXParam R ħ) (m : Monom4) :
    (A + B).coeff m = A.coeff m + B.coeff m := rfl
@[simp] lemma coeff_neg (A : WeylA2InvXParam R ħ) (m : Monom4) :
    (-A).coeff m = -A.coeff m := rfl
@[simp] lemma coeff_sub (A B : WeylA2InvXParam R ħ) (m : Monom4) :
    (A - B).coeff m = A.coeff m - B.coeff m := rfl
@[simp] lemma coeff_smul (r : R) (A : WeylA2InvXParam R ħ) (m : Monom4) :
    (r • A).coeff m = r * A.coeff m := by
  unfold coeff; simp
@[simp] lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → WeylA2InvXParam R ħ) (m : Monom4) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  unfold coeff; rw [toFinsupp_sum, Finsupp.finsetSum_apply]

@[simp] lemma single_zero (m : Monom4) : single (ħ := ħ) m (0 : R) = 0 := by
  ext m'; simp [single]

lemma single_add (m : Monom4) (r s : R) :
    single (ħ := ħ) m (r + s) = single m r + single m s := by
  ext m'; simp [single, Finsupp.single_add]

lemma smul_single (r s : R) (m : Monom4) :
    r • single (ħ := ħ) m s = single m (r * s) := by
  ext m'; simp [single, Finsupp.smul_single]

lemma eq_sum_single (A : WeylA2InvXParam R ħ) :
    A = A.toFinsupp.sum fun m r => single m r := by
  ext m
  unfold Finsupp.sum
  rw [toFinsupp_sum, Finsupp.finsetSum_apply]
  change A.toFinsupp m = ∑ x ∈ A.toFinsupp.support, (Finsupp.single x (A.toFinsupp x)) m
  rw [← Finsupp.finsetSum_apply]
  exact congrArg (fun f => f m) (Finsupp.sum_single A.toFinsupp).symm

end Additive

section Multiplication

variable {R : Type*} [CommRing R] {ħ : R}

/-- Integer PBW commutator coefficient `C(c₁, k) (a₂)_k C(d₁, l) (b₂)_l`. -/
def pbwCoeff (m₁ m₂ : Monom4) (k l : ℕ) : ℤ :=
  (Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
  ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l)

lemma pbwCoeff_eq_zero_of_lt (m₁ m₂ : Monom4) (k l : ℕ) (h : m₂.bq < l) :
    pbwCoeff m₁ m₂ k l = 0 := by
  unfold pbwCoeff
  rw [fallingFact_nat_eq_zero_of_lt m₂.bq l h, mul_zero, mul_zero]

/-- PBW normal-ordered product of two basis monomials in `A₂(R; ħ)[x⁻¹]`. -/
def mulMonom (ħ : R) (m₁ m₂ : Monom4) : WeylA2InvXParam R ħ :=
  ∑ k ∈ Finset.range (m₁.cp + 1), ∑ l ∈ Finset.range (m₁.dz + 1),
    single (Monom4.shift m₁ m₂ k l) ((pbwCoeff m₁ m₂ k l : R) * ħ ^ (k + l))

/-- Full PBW multiplication on `WeylA2InvXParam R ħ`. -/
def weylMul (A B : WeylA2InvXParam R ħ) : WeylA2InvXParam R ħ :=
  A.toFinsupp.sum fun m₁ r₁ =>
    B.toFinsupp.sum fun m₂ r₂ =>
      (r₁ * r₂) • mulMonom ħ m₁ m₂

def weylOne (ħ : R) : WeylA2InvXParam R ħ := single Monom4.one 1

lemma weylMul_single_single (m₁ m₂ : Monom4) (r₁ r₂ : R) :
    weylMul (single (ħ := ħ) m₁ r₁) (single m₂ r₂) = (r₁ * r₂) • mulMonom ħ m₁ m₂ := by
  rw [weylMul, toFinsupp_single, toFinsupp_single, Finsupp.sum_single_index,
      Finsupp.sum_single_index]
  · simp
  · simp [Finsupp.sum]

lemma weylMul_zero_left (A : WeylA2InvXParam R ħ) : weylMul 0 A = 0 := by
  simp [weylMul, Finsupp.sum]

lemma weylMul_zero_right (A : WeylA2InvXParam R ħ) : weylMul A 0 = 0 := by
  simp [weylMul, Finsupp.sum]

lemma weylMul_add_left (A B C : WeylA2InvXParam R ħ) :
    weylMul (A + B) C = weylMul A C + weylMul B C := by
  rw [weylMul, weylMul, weylMul, toFinsupp_add]
  refine Finsupp.sum_add_index' (fun _ => by simp [Finsupp.sum]) (fun m₁ r₁ s₁ => ?_)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m₂ _ => ?_
  rw [add_mul, add_smul]

lemma weylMul_add_right (A B C : WeylA2InvXParam R ħ) :
    weylMul A (B + C) = weylMul A B + weylMul A C := by
  rw [weylMul, weylMul, weylMul, toFinsupp_add, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m₁ _ => ?_
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun m₂ r₂ s₂ => ?_)
  rw [mul_add, add_smul]

lemma weylMul_smul_left (r : R) (A B : WeylA2InvXParam R ħ) :
    weylMul (r • A) B = r • weylMul A B := by
  rw [weylMul, weylMul, toFinsupp_smul]
  rw [Finsupp.sum_smul_index' (fun _ => by simp [Finsupp.sum])]
  unfold Finsupp.sum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  dsimp only
  rw [smul_eq_mul, mul_assoc, mul_smul]

lemma weylMul_smul_right (r : R) (A B : WeylA2InvXParam R ħ) :
    weylMul A (r • B) = r • weylMul A B := by
  rw [weylMul, weylMul, toFinsupp_smul]
  have hinner : ∀ (m₁ : Monom4) (r₁ : R),
      (r • B.toFinsupp).sum (fun m₂ r₂ => (r₁ * r₂) • mulMonom ħ m₁ m₂) =
      r • B.toFinsupp.sum (fun m₂ r₂ => (r₁ * r₂) • mulMonom ħ m₁ m₂) := by
    intro m₁ r₁
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    unfold Finsupp.sum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    dsimp only
    rw [smul_eq_mul, mul_left_comm, mul_smul]
  simp_rw [hinner]
  unfold Finsupp.sum
  rw [Finset.smul_sum]

lemma weylMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → WeylA2InvXParam R ħ)
    (B : WeylA2InvXParam R ħ) :
    weylMul (∑ i ∈ s, f i) B = ∑ i ∈ s, weylMul (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weylMul_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, weylMul_add_left, ih]

lemma weylMul_sum_right {ι : Type*} (A : WeylA2InvXParam R ħ) (s : Finset ι)
    (f : ι → WeylA2InvXParam R ħ) :
    weylMul A (∑ i ∈ s, f i) = ∑ i ∈ s, weylMul A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weylMul_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, weylMul_add_right, ih]

lemma mulMonom_one_left (m : Monom4) : mulMonom ħ Monom4.one m = single m 1 := by
  unfold mulMonom Monom4.one pbwCoeff Monom4.shift
  simp

lemma mulMonom_one_right (m : Monom4) : mulMonom ħ m Monom4.one = single m 1 := by
  unfold mulMonom
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · unfold Monom4.one pbwCoeff Monom4.shift; simp
    · intro l _ hl
      unfold pbwCoeff Monom4.one
      simp [fallingFact_zero_base l (Nat.pos_of_ne_zero hl)]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    unfold pbwCoeff Monom4.one
    simp [fallingFact_zero_base k (Nat.pos_of_ne_zero hk)]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

lemma weylMul_one_left (A : WeylA2InvXParam R ħ) : weylMul (weylOne ħ) A = A := by
  rw [weylOne, weylMul, toFinsupp_single, Finsupp.sum_single_index (by simp [Finsupp.sum])]
  conv_rhs => rw [eq_sum_single A]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [one_mul, mulMonom_one_left, smul_single, mul_one]

lemma weylMul_one_right (A : WeylA2InvXParam R ħ) : weylMul A (weylOne ħ) = A := by
  rw [weylOne, weylMul, toFinsupp_single]
  conv_rhs => rw [eq_sum_single A]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [Finsupp.sum_single_index (by simp), mul_one, mulMonom_one_right, smul_single, mul_one]

/-- Coefficient-ring transfer map `WeylA2InvXParam R ħ₁ → WeylA2InvXParam S ħ₂`. -/
def mapBaseInvX {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (A : WeylA2InvXParam R ħ₁) : WeylA2InvXParam S ħ₂ :=
  ⟨A.toFinsupp.mapRange f f.map_zero⟩

@[simp] lemma mapBaseInvX_single {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (m : Monom4) (r : R) :
    mapBaseInvX (ħ₂ := ħ₂) f (single (ħ := ħ₁) m r) = single m (f r) := by
  ext m'; simp [mapBaseInvX, single, Finsupp.mapRange_single]

lemma mapBaseInvX_zero {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S) :
    mapBaseInvX (ħ₁ := ħ₁) (ħ₂ := ħ₂) f 0 = 0 := by
  ext m; simp [mapBaseInvX]

lemma mapBaseInvX_add {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (A B : WeylA2InvXParam R ħ₁) :
    mapBaseInvX (ħ₂ := ħ₂) f (A + B) = mapBaseInvX f A + mapBaseInvX f B := by
  ext m; simp [mapBaseInvX]

lemma mapBaseInvX_smul {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (r : R) (A : WeylA2InvXParam R ħ₁) :
    mapBaseInvX (ħ₂ := ħ₂) f (r • A) = f r • mapBaseInvX f A := by
  ext m; simp [mapBaseInvX]

lemma mapBaseInvX_sum {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    {ι : Type*} (s : Finset ι) (g : ι → WeylA2InvXParam R ħ₁) :
    mapBaseInvX (ħ₂ := ħ₂) f (∑ i ∈ s, g i) = ∑ i ∈ s, mapBaseInvX f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mapBaseInvX_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, mapBaseInvX_add, ih]

lemma mapBaseInvX_mulMonom {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (hf : f ħ₁ = ħ₂) (m₁ m₂ : Monom4) :
    mapBaseInvX (ħ₂ := ħ₂) f (mulMonom ħ₁ m₁ m₂) = mulMonom ħ₂ m₁ m₂ := by
  unfold mulMonom
  rw [mapBaseInvX_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mapBaseInvX_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mapBaseInvX_single, map_mul, map_intCast, map_pow, hf]

lemma mapBaseInvX_weylMul {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (hf : f ħ₁ = ħ₂) (A B : WeylA2InvXParam R ħ₁) :
    mapBaseInvX (ħ₂ := ħ₂) f (weylMul A B) =
    weylMul (mapBaseInvX f A) (mapBaseInvX f B) := by
  conv_lhs => rw [eq_sum_single A, eq_sum_single B]
  conv_rhs => rw [eq_sum_single A, eq_sum_single B]
  unfold Finsupp.sum
  rw [weylMul_sum_left, mapBaseInvX_sum, mapBaseInvX_sum, weylMul_sum_left]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [weylMul_sum_right, mapBaseInvX_sum, mapBaseInvX_sum, weylMul_sum_right]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [weylMul_single_single, mapBaseInvX_smul, mapBaseInvX_mulMonom f hf,
      mapBaseInvX_single, mapBaseInvX_single, weylMul_single_single, map_mul]

/-! #### Faithful Differential-Operator Representation for Universal `WeylA2InvXParam (Polynomial ℤ) X` -/

abbrev TestMod := (ℤ × ℤ) →₀ Polynomial ℤ

def actMonom (m : Monom4) (t : ℤ × ℤ) : TestMod :=
  Finsupp.single (t.1 + m.ax - (m.cp : ℤ), t.2 + (m.bq : ℤ) - (m.dz : ℤ))
    (Polynomial.C (fallingFact t.1 m.cp * fallingFact t.2 m.dz) * Polynomial.X ^ (m.cp + m.dz))

def act (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (v : TestMod) : TestMod :=
  A.toFinsupp.sum fun m r => v.sum fun t s => (r * s) • actMonom m t

lemma act_zero_left (v : TestMod) : act 0 v = 0 := by simp [act, Finsupp.sum]
lemma act_zero_right (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) : act A 0 = 0 := by
  simp [act, Finsupp.sum]

lemma act_add_left (A B : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (v : TestMod) :
    act (A + B) v = act A v + act B v := by
  rw [act, act, act, toFinsupp_add]
  refine Finsupp.sum_add_index' (fun _ => by simp [Finsupp.sum]) (fun m r₁ r₂ => ?_)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun t _ => ?_
  rw [add_mul, add_smul]

lemma act_add_right (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (v w : TestMod) :
    act A (v + w) = act A v + act A w := by
  rw [act, act, act, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m _ => ?_
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun t s₁ s₂ => ?_)
  rw [mul_add, add_smul]

lemma act_smul_left (c : Polynomial ℤ) (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X)
    (v : TestMod) : act (c • A) v = c • act A v := by
  rw [act, act, toFinsupp_smul, Finsupp.sum_smul_index' (fun _ => by simp [Finsupp.sum])]
  unfold Finsupp.sum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only; rw [smul_eq_mul, mul_assoc, mul_smul]

lemma act_smul_right (c : Polynomial ℤ) (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X)
    (v : TestMod) : act A (c • v) = c • act A v := by
  rw [act, act]
  have hinner : ∀ (m : Monom4) (r : Polynomial ℤ),
      (c • v).sum (fun t s => (r * s) • actMonom m t) =
      c • v.sum (fun t s => (r * s) • actMonom m t) := by
    intro m r
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    unfold Finsupp.sum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only; rw [smul_eq_mul, mul_left_comm, mul_smul]
  simp_rw [hinner]
  unfold Finsupp.sum; rw [Finset.smul_sum]

lemma act_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (v : TestMod) :
    act (∑ i ∈ s, f i) v = ∑ i ∈ s, act (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, act_add_left, ih]

lemma act_single_single (m : Monom4) (r : Polynomial ℤ) (t : ℤ × ℤ) (s : Polynomial ℤ) :
    act (single m r) (Finsupp.single t s) = (r * s) • actMonom m t := by
  rw [act, toFinsupp_single, Finsupp.sum_single_index (by simp [Finsupp.sum]),
      Finsupp.sum_single_index (by simp)]

lemma act_mulMonom_single (m₁ m₂ : Monom4) (t : ℤ × ℤ) :
    act (mulMonom Polynomial.X m₁ m₂) (Finsupp.single t 1) =
    act (single m₁ 1) (act (single m₂ 1) (Finsupp.single t 1)) := by
  rw [act_single_single, one_mul, one_smul]
  unfold actMonom
  rw [act_single_single, one_mul]
  unfold mulMonom
  rw [act_sum_left]
  simp_rw [act_sum_left, act_single_single, mul_one]
  set tOut : ℤ × ℤ :=
    (t.1 + m₁.ax + m₂.ax - (m₁.cp : ℤ) - (m₂.cp : ℤ),
     t.2 + (m₁.bq : ℤ) + (m₂.bq : ℤ) - (m₁.dz : ℤ) - (m₂.dz : ℤ))
  have hterm :
      ∀ k ∈ Finset.range (m₁.cp + 1), ∀ l ∈ Finset.range (m₁.dz + 1),
        (((pbwCoeff m₁ m₂ k l : ℤ) : Polynomial ℤ) * Polynomial.X ^ (k + l)) •
          actMonom (Monom4.shift m₁ m₂ k l) t =
        Finsupp.single tOut
          (Polynomial.C
            (((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
                fallingFact t.1 (m₁.cp - k + m₂.cp)) *
             ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
                fallingFact t.2 (m₁.dz - l + m₂.dz))) *
            Polynomial.X ^ (m₁.cp + m₂.cp + m₁.dz + m₂.dz)) := by
    intro k hk l hl
    have hk' : k ≤ m₁.cp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hl' : l ≤ m₁.dz := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    by_cases hbl : m₂.bq < l
    · have hp0 : pbwCoeff m₁ m₂ k l = 0 := pbwCoeff_eq_zero_of_lt m₁ m₂ k l hbl
      have hf0 : fallingFact (m₂.bq : ℤ) l = 0 := fallingFact_nat_eq_zero_of_lt m₂.bq l hbl
      simp [hp0, hf0]
    · have hlb : l ≤ m₂.bq := Nat.le_of_not_lt hbl
      unfold actMonom pbwCoeff Monom4.shift
      rw [Finsupp.smul_single]
      have htOut_eq :
          (t.1 + (m₁.ax + m₂.ax - (k : ℤ)) - ((m₁.cp - k + m₂.cp : ℕ) : ℤ),
           t.2 + ((m₁.bq + (m₂.bq - l) : ℕ) : ℤ) - ((m₁.dz - l + m₂.dz : ℕ) : ℤ)) = tOut := by
        have hck : ((m₁.cp - k + m₂.cp : ℕ) : ℤ) = (m₁.cp : ℤ) - (k : ℤ) + (m₂.cp : ℤ) := by
          rw [Nat.cast_add, Nat.cast_sub hk']
        have hdl : ((m₁.dz - l + m₂.dz : ℕ) : ℤ) = (m₁.dz : ℤ) - (l : ℤ) + (m₂.dz : ℤ) := by
          rw [Nat.cast_add, Nat.cast_sub hl']
        have hblc : ((m₁.bq + (m₂.bq - l) : ℕ) : ℤ) = (m₁.bq : ℤ) + ((m₂.bq : ℤ) - (l : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_sub hlb]
        dsimp only [tOut]
        refine Prod.ext ?_ ?_
        · simp only; rw [hck]; ring
        · simp only; rw [hdl, hblc]; ring
      rw [htOut_eq]
      congr 1
      have hexp : k + l + ((m₁.cp - k + m₂.cp) + (m₁.dz - l + m₂.dz)) =
          m₁.cp + m₂.cp + m₁.dz + m₂.dz := by omega
      simp only [smul_eq_mul, ← Polynomial.C_eq_intCast]
      calc
        Polynomial.C
            ((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
              ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l)) *
          Polynomial.X ^ (k + l) *
          (Polynomial.C (fallingFact t.1 (m₁.cp - k + m₂.cp) *
              fallingFact t.2 (m₁.dz - l + m₂.dz)) *
            Polynomial.X ^ (m₁.cp - k + m₂.cp + (m₁.dz - l + m₂.dz)))
          = (Polynomial.C
              ((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
                ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l)) *
             Polynomial.C (fallingFact t.1 (m₁.cp - k + m₂.cp) *
                fallingFact t.2 (m₁.dz - l + m₂.dz))) *
            (Polynomial.X ^ (k + l) *
             Polynomial.X ^ (m₁.cp - k + m₂.cp + (m₁.dz - l + m₂.dz))) := by ring
        _ = Polynomial.C
              (((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
                  fallingFact t.1 (m₁.cp - k + m₂.cp)) *
               ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
                  fallingFact t.2 (m₁.dz - l + m₂.dz))) *
            Polynomial.X ^ (m₁.cp + m₂.cp + m₁.dz + m₂.dz) := by
          rw [← map_mul, ← pow_add, hexp]; congr 2; ring
  have hlhs :
      (∑ k ∈ Finset.range (m₁.cp + 1), ∑ l ∈ Finset.range (m₁.dz + 1),
        (((pbwCoeff m₁ m₂ k l : ℤ) : Polynomial ℤ) * Polynomial.X ^ (k + l)) •
          actMonom (Monom4.shift m₁ m₂ k l) t) =
      Finsupp.single tOut
        (Polynomial.C
          ((∑ k ∈ Finset.range (m₁.cp + 1),
              (Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
                fallingFact t.1 (m₁.cp - k + m₂.cp)) *
           (∑ l ∈ Finset.range (m₁.dz + 1),
              (Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
                fallingFact t.2 (m₁.dz - l + m₂.dz))) *
          Polynomial.X ^ (m₁.cp + m₂.cp + m₁.dz + m₂.dz)) := by
    apply Finsupp.ext
    intro u
    rw [Finsupp.finsetSum_apply]
    simp_rw [Finsupp.finsetSum_apply]
    have hcongr :
        ∑ k ∈ Finset.range (m₁.cp + 1), ∑ l ∈ Finset.range (m₁.dz + 1),
          ((((pbwCoeff m₁ m₂ k l : ℤ) : Polynomial ℤ) * Polynomial.X ^ (k + l)) •
            actMonom (Monom4.shift m₁ m₂ k l) t) u =
        ∑ k ∈ Finset.range (m₁.cp + 1), ∑ l ∈ Finset.range (m₁.dz + 1),
          (Finsupp.single tOut
            (Polynomial.C
              (((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
                  fallingFact t.1 (m₁.cp - k + m₂.cp)) *
               ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
                  fallingFact t.2 (m₁.dz - l + m₂.dz))) *
              Polynomial.X ^ (m₁.cp + m₂.cp + m₁.dz + m₂.dz))) u := by
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
      rw [hterm k hk l hl]
    rw [hcongr]
    by_cases hu : tOut = u
    · subst hu
      simp only [Finsupp.single_eq_same]
      simp_rw [← Finset.sum_mul, ← map_sum]
      congr 2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    · simp only [Finsupp.single_eq_of_ne (Ne.symm hu), Finset.sum_const_zero]
  rw [hlhs]
  have hxsum :
      ∑ k ∈ Finset.range (m₁.cp + 1),
        (Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
          fallingFact t.1 (m₁.cp - k + m₂.cp) =
      fallingFact t.1 m₂.cp * fallingFact (t.1 + m₂.ax - (m₂.cp : ℤ)) m₁.cp := by
    have hrew :
        ∑ k ∈ Finset.range (m₁.cp + 1),
          (Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
            fallingFact t.1 (m₁.cp - k + m₂.cp) =
        fallingFact t.1 m₂.cp *
          ∑ k ∈ Finset.range (m₁.cp + 1),
            (Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
              fallingFact (t.1 - (m₂.cp : ℤ)) (m₁.cp - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_comm (m₁.cp - k) m₂.cp, fallingFact_add]; ring
    rw [hrew, fallingFact_chu_vandermonde]
    have heq : m₂.ax + (t.1 - (m₂.cp : ℤ)) = t.1 + m₂.ax - (m₂.cp : ℤ) := by ring
    rw [heq]
  have hqsum :
      ∑ l ∈ Finset.range (m₁.dz + 1),
        (Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
          fallingFact t.2 (m₁.dz - l + m₂.dz) =
      fallingFact t.2 m₂.dz * fallingFact (t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ)) m₁.dz := by
    have hrew :
        ∑ l ∈ Finset.range (m₁.dz + 1),
          (Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
            fallingFact t.2 (m₁.dz - l + m₂.dz) =
        fallingFact t.2 m₂.dz *
          ∑ l ∈ Finset.range (m₁.dz + 1),
            (Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
              fallingFact (t.2 - (m₂.dz : ℤ)) (m₁.dz - l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.add_comm (m₁.dz - l) m₂.dz, fallingFact_add]; ring
    rw [hrew, fallingFact_chu_vandermonde]
    have heq : (m₂.bq : ℤ) + (t.2 - (m₂.dz : ℤ)) = t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ) := by ring
    rw [heq]
  rw [hxsum, hqsum]
  unfold actMonom
  rw [Finsupp.smul_single]
  have hrhs_t :
      (t.1 + m₂.ax - (m₂.cp : ℤ) + m₁.ax - (m₁.cp : ℤ),
       t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ) + (m₁.bq : ℤ) - (m₁.dz : ℤ)) = tOut := by
    dsimp only [tOut]; refine Prod.ext ?_ ?_ <;> (simp only; ring)
  rw [hrhs_t]
  congr 1
  simp only [smul_eq_mul]
  have hexp : m₂.cp + m₂.dz + (m₁.cp + m₁.dz) = m₁.cp + m₂.cp + m₁.dz + m₂.dz := by omega
  calc
    Polynomial.C
        (fallingFact t.1 m₂.cp * fallingFact (t.1 + m₂.ax - (m₂.cp : ℤ)) m₁.cp *
         (fallingFact t.2 m₂.dz * fallingFact (t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ)) m₁.dz)) *
      Polynomial.X ^ (m₁.cp + m₂.cp + m₁.dz + m₂.dz)
      = Polynomial.C
          ((fallingFact t.1 m₂.cp * fallingFact t.2 m₂.dz) *
           (fallingFact (t.1 + m₂.ax - (m₂.cp : ℤ)) m₁.cp *
            fallingFact (t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ)) m₁.dz)) *
        Polynomial.X ^ (m₂.cp + m₂.dz + (m₁.cp + m₁.dz)) := by rw [hexp]; congr 2; ring
    _ = Polynomial.C (fallingFact t.1 m₂.cp * fallingFact t.2 m₂.dz) *
        Polynomial.X ^ (m₂.cp + m₂.dz) *
        (Polynomial.C (fallingFact (t.1 + m₂.ax - (m₂.cp : ℤ)) m₁.cp *
            fallingFact (t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ)) m₁.dz) *
          Polynomial.X ^ (m₁.cp + m₁.dz)) := by rw [map_mul, pow_add]; ring

lemma act_mul (A B : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (v : TestMod) :
    act (weylMul A B) v = act A (act B v) := by
  have hbase : ∀ (A B : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (t : ℤ × ℤ),
      act (weylMul A B) (Finsupp.single t 1) = act A (act B (Finsupp.single t 1)) := by
    intro A B t
    conv_lhs => rw [eq_sum_single A, eq_sum_single B]
    conv_rhs => rw [eq_sum_single A, eq_sum_single B]
    unfold Finsupp.sum
    rw [weylMul_sum_left, act_sum_left, act_sum_left]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [weylMul_sum_right, act_sum_left, act_sum_left]
    have hact_sum_r : ∀ (s : Finset Monom4) (g : Monom4 → TestMod),
        act (single m₁ (A.toFinsupp m₁)) (∑ m₂ ∈ s, g m₂) =
        ∑ m₂ ∈ s, act (single m₁ (A.toFinsupp m₁)) (g m₂) := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => simp [act_zero_right]
      | insert a s ha ih => simp [Finset.sum_insert ha, act_add_right, ih]
    rw [hact_sum_r]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    dsimp only
    rw [weylMul_single_single, act_smul_left, act_mulMonom_single]
    have h1 : single (ħ := Polynomial.X) m₁ (A.toFinsupp m₁) = A.toFinsupp m₁ • single m₁ 1 := by
      rw [smul_single, mul_one]
    have h2 : single (ħ := Polynomial.X) m₂ (B.toFinsupp m₂) = B.toFinsupp m₂ • single m₂ 1 := by
      rw [smul_single, mul_one]
    rw [h1, h2, act_smul_left, act_smul_left, act_smul_right, mul_smul]
  have hv_eq : v = ∑ t ∈ v.support, (v t) • Finsupp.single t (1 : Polynomial ℤ) := by
    apply Finsupp.ext
    intro u
    rw [Finsupp.finsetSum_apply]
    by_cases hu : u ∈ v.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro t _ htu
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne htu.symm]
      · intro h; exact absurd hu h
    · rw [Finsupp.notMem_support_iff.mp hu]
      refine (Finset.sum_eq_zero fun t ht => ?_).symm
      have htu : t ≠ u := fun h => hu (h ▸ ht)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne htu.symm]
  have hlin : ∀ (X : WeylA2InvXParam (Polynomial ℤ) Polynomial.X)
      (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → TestMod),
      act X (∑ t ∈ s, f t) = ∑ t ∈ s, act X (f t) := by
    intro X s f; classical
    induction s using Finset.induction_on with
    | empty => simp [act_zero_right]
    | insert a s ha ih => simp [Finset.sum_insert ha, act_add_right, ih]
  conv_lhs => rw [hv_eq]
  conv_rhs => rw [hv_eq]
  rw [hlin, hlin, hlin]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [act_smul_right, act_smul_right, act_smul_right, hbase]

theorem act_faithful (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X)
    (h : ∀ t : ℤ × ℤ, act A (Finsupp.single t 1) = 0) : A = 0 := by
  have hstrong : ∀ N : ℕ, ∀ m : Monom4, m.cp + m.dz = N → A.coeff m = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro m hN
      set t₀ : ℤ × ℤ := ((m.cp : ℤ), (m.dz : ℤ))
      set u₀ : ℤ × ℤ := (m.ax, (m.bq : ℤ))
      have heval :
          ∑ m' ∈ A.toFinsupp.support,
            ((Finsupp.single t₀ (1 : Polynomial ℤ)).sum
              fun t s => (A.toFinsupp m' * s) • actMonom m' t) u₀ = 0 := by
        have h0 : (act A (Finsupp.single t₀ 1)) u₀ = 0 := by rw [h t₀]; rfl
        rw [act] at h0
        change (∑ m' ∈ A.toFinsupp.support,
          (Finsupp.single t₀ (1 : Polynomial ℤ)).sum
            fun t s => (A.toFinsupp m' * s) • actMonom m' t) u₀ = 0 at h0
        rwa [Finsupp.finsetSum_apply] at h0
      have hterm_zero : ∀ m' ∈ A.toFinsupp.support, m' ≠ m →
          ((Finsupp.single t₀ (1 : Polynomial ℤ)).sum
            fun t s => (A.toFinsupp m' * s) • actMonom m' t) u₀ = 0 := by
        intro m' _ hne
        rw [Finsupp.sum_single_index (by simp), mul_one]
        unfold actMonom
        rw [Finsupp.smul_single, Finsupp.single_apply]
        split_ifs with heq
        · simp only [t₀, u₀, Prod.mk.injEq] at heq
          rcases heq with ⟨hax, hbq⟩
          by_cases hc : m.cp < m'.cp
          · rw [fallingFact_nat_eq_zero_of_lt m.cp m'.cp hc]; simp
          · by_cases hd : m.dz < m'.dz
            · rw [fallingFact_nat_eq_zero_of_lt m.dz m'.dz hd]; simp
            · by_cases hlt : m'.cp + m'.dz < N
              · have hz : A.coeff m' = 0 := ih (m'.cp + m'.dz) hlt m' rfl
                change A.toFinsupp m' * _ = 0
                change A.toFinsupp m' = 0 at hz
                rw [hz, zero_mul]
              · exfalso
                have hcp_eq : m'.cp = m.cp := by omega
                have hdz_eq : m'.dz = m.dz := by omega
                have hax_eq : m'.ax = m.ax := by omega
                have hbq_eq : m'.bq = m.bq := by omega
                exact hne (Monom4.ext hax_eq hbq_eq hcp_eq hdz_eq)
        · rfl
      by_cases hm : m ∈ A.toFinsupp.support
      · rw [Finset.sum_eq_single m hterm_zero (fun hnot => absurd hm hnot)] at heval
        rw [Finsupp.sum_single_index (by simp), mul_one] at heval
        unfold actMonom at heval
        rw [Finsupp.smul_single] at heval
        have hcoord :
            ((m.cp : ℤ) + m.ax - (m.cp : ℤ), (m.dz : ℤ) + (m.bq : ℤ) - (m.dz : ℤ)) = u₀ := by
          dsimp only [u₀]; refine Prod.ext ?_ ?_ <;> (simp only; omega)
        rw [hcoord, Finsupp.single_eq_same] at heval
        simp only [smul_eq_mul] at heval
        have hnz1 : Polynomial.C (fallingFact (m.cp : ℤ) m.cp * fallingFact (m.dz : ℤ) m.dz) ≠ 0 := by
          rw [Polynomial.C_ne_zero]
          exact mul_ne_zero (fallingFact_nat_self_ne_zero m.cp) (fallingFact_nat_self_ne_zero m.dz)
        have hnz2 : (Polynomial.X : Polynomial ℤ) ^ (m.cp + m.dz) ≠ 0 :=
          pow_ne_zero _ Polynomial.X_ne_zero
        exact (mul_eq_zero.mp heval).resolve_right (mul_ne_zero hnz1 hnz2)
      · exact Finsupp.notMem_support_iff.mp hm
  apply ext
  intro m
  exact hstrong (m.cp + m.dz) m rfl

theorem weylMul_assoc_polyZ (A B C : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) :
    weylMul (weylMul A B) C = weylMul A (weylMul B C) := by
  have hdiff : weylMul (weylMul A B) C - weylMul A (weylMul B C) = 0 := by
    apply act_faithful
    intro t
    have hsub : ∀ X Y : WeylA2InvXParam (Polynomial ℤ) Polynomial.X,
        act (X - Y) (Finsupp.single t 1) =
        act X (Finsupp.single t 1) - act Y (Finsupp.single t 1) := by
      intro X Y
      have : X - Y = X + (-1 : Polynomial ℤ) • Y := by ext m; simp [sub_eq_add_neg]
      rw [this, act_add_left, act_smul_left, neg_one_smul, sub_eq_add_neg]
    rw [hsub, act_mul, act_mul, act_mul, act_mul, sub_self]
  exact sub_eq_zero.mp hdiff

theorem weylMul_assoc (A B C : WeylA2InvXParam R ħ) :
    weylMul (weylMul A B) C = weylMul A (weylMul B C) := by
  have hbasis : ∀ m₁ m₂ m₃ : Monom4,
      weylMul (weylMul (single (ħ := ħ) m₁ 1) (single m₂ 1)) (single m₃ 1) =
      weylMul (single (ħ := ħ) m₁ 1) (weylMul (single m₂ 1) (single m₃ 1)) := by
    intro m₁ m₂ m₃
    let ev : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) ħ
    have hevX : ev Polynomial.X = ħ := by simp [ev]
    have h := congrArg (mapBaseInvX (ħ₂ := ħ) ev)
      (weylMul_assoc_polyZ (single m₁ 1) (single m₂ 1) (single m₃ 1))
    simpa only [mapBaseInvX_weylMul ev hevX, mapBaseInvX_single, map_one] using h
  conv_lhs => rw [eq_sum_single A, eq_sum_single B, eq_sum_single C]
  conv_rhs => rw [eq_sum_single A, eq_sum_single B, eq_sum_single C]
  unfold Finsupp.sum
  dsimp only
  rw [weylMul_sum_left, weylMul_sum_left, weylMul_sum_left]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  conv_lhs => arg 1; rw [weylMul_sum_right]
  rw [weylMul_sum_left]
  conv_rhs => arg 2; rw [weylMul_sum_left]
  rw [weylMul_sum_right]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [weylMul_sum_right]
  conv_rhs => arg 2; rw [weylMul_sum_right]
  rw [weylMul_sum_right]
  refine Finset.sum_congr rfl fun m₃ _ => ?_
  have h1 : single (ħ := ħ) m₁ (A.toFinsupp m₁) = A.toFinsupp m₁ • single m₁ 1 := by
    rw [smul_single, mul_one]
  have h2 : single (ħ := ħ) m₂ (B.toFinsupp m₂) = B.toFinsupp m₂ • single m₂ 1 := by
    rw [smul_single, mul_one]
  have h3 : single (ħ := ħ) m₃ (C.toFinsupp m₃) = C.toFinsupp m₃ • single m₃ 1 := by
    rw [smul_single, mul_one]
  rw [h1, h2, h3]
  simp only [weylMul_smul_left, weylMul_smul_right, hbasis]

instance instRing : Ring (WeylA2InvXParam R ħ) where
  mul := weylMul
  one := weylOne ħ
  mul_assoc := weylMul_assoc
  one_mul := weylMul_one_left
  mul_one := weylMul_one_right
  left_distrib := weylMul_add_right
  right_distrib := weylMul_add_left
  zero_mul := weylMul_zero_left
  mul_zero := weylMul_zero_right

lemma one_def : (1 : WeylA2InvXParam R ħ) = single Monom4.one 1 := rfl
lemma single_mul_single (m₁ m₂ : Monom4) (r₁ r₂ : R) :
    (single (ħ := ħ) m₁ r₁) * (single m₂ r₂) = (r₁ * r₂) • mulMonom ħ m₁ m₂ :=
  weylMul_single_single m₁ m₂ r₁ r₂

instance instAlgebra : Algebra R (WeylA2InvXParam R ħ) where
  algebraMap :=
    { toFun := fun r => single Monom4.one r
      map_one' := rfl
      map_mul' := fun r s => by
        rw [single_mul_single, mulMonom_one_left, smul_single, mul_one]
      map_zero' := single_zero _
      map_add' := fun r s => single_add _ r s }
  commutes' := fun r A => by
    have h1 : single (ħ := ħ) Monom4.one r = r • weylOne ħ := by
      rw [weylOne, smul_single, mul_one]
    have hL : weylMul (single (ħ := ħ) Monom4.one r) A = r • A := by
      rw [h1, weylMul_smul_left, weylMul_one_left]
    have hR : weylMul A (single (ħ := ħ) Monom4.one r) = r • A := by
      rw [h1, weylMul_smul_right, weylMul_one_right]
    exact hL.trans hR.symm
  smul_def' := fun r A => by
    have h1 : single (ħ := ħ) Monom4.one r = r • weylOne ħ := by
      rw [weylOne, smul_single, mul_one]
    change r • A = weylMul (single (ħ := ħ) Monom4.one r) A
    rw [h1, weylMul_smul_left, weylMul_one_left]

/-- Base-change ring homomorphism `WeylA2InvXParam R ħ₁ →+* WeylA2InvXParam S ħ₂`. -/
def mapBaseInvXHom {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S) (hf : f ħ₁ = ħ₂) :
    WeylA2InvXParam R ħ₁ →+* WeylA2InvXParam S ħ₂ where
  toFun := mapBaseInvX f
  map_one' := by simp [one_def]
  map_mul' := mapBaseInvX_weylMul f hf
  map_zero' := mapBaseInvX_zero f
  map_add' := mapBaseInvX_add f

@[simp] lemma mapBaseInvXHom_single {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S}
    (f : R →+* S) (hf : f ħ₁ = ħ₂) (m : Monom4) (r : R) :
    mapBaseInvXHom f hf (single m r) = single m (f r) :=
  mapBaseInvX_single f m r

end Multiplication

section GeneratorsAndUniversalProperty

variable {R : Type*} [CommRing R] {ħ : R}

def X : WeylA2InvXParam R ħ := single ⟨1, 0, 0, 0⟩ 1
def Xinv : WeylA2InvXParam R ħ := single ⟨-1, 0, 0, 0⟩ 1
def Q : WeylA2InvXParam R ħ := single ⟨0, 1, 0, 0⟩ 1
def P : WeylA2InvXParam R ħ := single ⟨0, 0, 1, 0⟩ 1
def Z : WeylA2InvXParam R ħ := single ⟨0, 0, 0, 1⟩ 1

lemma X_mul_Xinv : (X : WeylA2InvXParam R ħ) * Xinv = 1 := by
  rw [X, Xinv, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [one_def, Monom4.one]

lemma Xinv_mul_X : (Xinv : WeylA2InvXParam R ħ) * X = 1 := by
  rw [X, Xinv, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [one_def, Monom4.one]

lemma isUnit_X : IsUnit (X : WeylA2InvXParam R ħ) :=
  ⟨⟨X, Xinv, X_mul_Xinv, Xinv_mul_X⟩, rfl⟩

lemma X_mul_single (m : Monom4) (r : R) :
    (X : WeylA2InvXParam R ħ) * single m r = single ⟨m.ax + 1, m.bq, m.cp, m.dz⟩ r := by
  rw [X, single_mul_single, one_mul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [smul_single, add_comm]

lemma Xinv_mul_single (m : Monom4) (r : R) :
    (Xinv : WeylA2InvXParam R ħ) * single m r = single ⟨m.ax - 1, m.bq, m.cp, m.dz⟩ r := by
  rw [Xinv, single_mul_single, one_mul]
  unfold mulMonom pbwCoeff Monom4.shift
  have h1 : (-1 : ℤ) + m.ax = m.ax - 1 := by ring
  simp [smul_single, h1]

lemma Q_mul_single (m : Monom4) (r : R) :
    (Q : WeylA2InvXParam R ħ) * single m r = single ⟨m.ax, m.bq + 1, m.cp, m.dz⟩ r := by
  rw [Q, single_mul_single, one_mul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [smul_single, Nat.add_comm]

lemma single_mul_P (m : Monom4) (r : R) :
    single (ħ := ħ) m r * P = single ⟨m.ax, m.bq, m.cp + 1, m.dz⟩ r := by
  rw [P, single_mul_single, mul_one]
  unfold mulMonom
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · unfold pbwCoeff Monom4.shift; simp [smul_single]
    · intro l _ hl; unfold pbwCoeff; simp [fallingFact_zero_base l (Nat.pos_of_ne_zero hl)]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    unfold pbwCoeff; simp [fallingFact_zero_base k (Nat.pos_of_ne_zero hk)]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

lemma single_mul_Z (m : Monom4) (r : R) :
    single (ħ := ħ) m r * Z = single ⟨m.ax, m.bq, m.cp, m.dz + 1⟩ r := by
  rw [Z, single_mul_single, mul_one]
  unfold mulMonom
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · unfold pbwCoeff Monom4.shift; simp [smul_single]
    · intro l _ hl; unfold pbwCoeff; simp [fallingFact_zero_base l (Nat.pos_of_ne_zero hl)]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    unfold pbwCoeff; simp [fallingFact_zero_base k (Nat.pos_of_ne_zero hk)]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

lemma bracket_P_X : (P : WeylA2InvXParam R ħ) * X - X * P = algebraMap R _ ħ := by
  rw [P, X, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom
  simp [Finset.sum_range_succ, pbwCoeff, Monom4.shift, fallingFact, Algebra.algebraMap_eq_smul_one,
        one_def, Monom4.one, smul_single]

lemma bracket_Z_Q : (Z : WeylA2InvXParam R ħ) * Q - Q * Z = algebraMap R _ ħ := by
  rw [Z, Q, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom
  simp [Finset.sum_range_succ, pbwCoeff, Monom4.shift, fallingFact, Algebra.algebraMap_eq_smul_one,
        one_def, Monom4.one, smul_single]

lemma comm_X_Q : (X : WeylA2InvXParam R ħ) * Q = Q * X := by
  rw [X, Q, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift; simp

lemma comm_P_Z : (P : WeylA2InvXParam R ħ) * Z = Z * P := by
  rw [P, Z, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [Finset.sum_range_succ, fallingFact]

lemma comm_P_Q : (P : WeylA2InvXParam R ħ) * Q = Q * P := by
  rw [P, Q, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [Finset.sum_range_succ, fallingFact]

lemma comm_Z_X : (Z : WeylA2InvXParam R ħ) * X = X * Z := by
  rw [Z, X, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [Finset.sum_range_succ, fallingFact]

/-- Integer power `u^a` in an associative ring given `u` and its two-sided inverse `uInv`. -/
def zpowWithInv {A : Type*} [Ring A] (u uInv : A) : ℤ → A
  | Int.ofNat n => u ^ n
  | Int.negSucc n => uInv ^ (n + 1)

@[simp] lemma zpowWithInv_zero {A : Type*} [Ring A] (u uInv : A) :
    zpowWithInv u uInv 0 = 1 := pow_zero u
@[simp] lemma zpowWithInv_one {A : Type*} [Ring A] (u uInv : A) :
    zpowWithInv u uInv 1 = u := pow_one u
@[simp] lemma zpowWithInv_neg_one {A : Type*} [Ring A] (u uInv : A) :
    zpowWithInv u uInv (-1) = uInv := pow_one uInv

lemma zpowWithInv_add {A : Type*} [Ring A] {u uInv : A}
    (h1 : u * uInv = 1) (h2 : uInv * u = 1) :
    ∀ a b : ℤ, zpowWithInv u uInv (a + b) = zpowWithInv u uInv a * zpowWithInv u uInv b := by
  have hu_step_r : ∀ n : ℕ, u ^ (n + 1) * uInv = u ^ n := by
    intro n; rw [pow_succ, mul_assoc, h1, mul_one]
  have hinv_step_r : ∀ n : ℕ, uInv ^ (n + 1) * u = uInv ^ n := by
    intro n; rw [pow_succ, mul_assoc, h2, mul_one]
  have hstep_pos : ∀ a : ℤ, zpowWithInv u uInv (a + 1) = zpowWithInv u uInv a * u := by
    intro a
    cases a with
    | ofNat n =>
      have h : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
      rw [h]; exact pow_succ u n
    | negSucc n =>
      cases n with
      | zero =>
        have h : Int.negSucc 0 + 1 = 0 := rfl
        rw [h, zpowWithInv_zero]; change 1 = uInv ^ 1 * u; rw [pow_one, h2]
      | succ k =>
        have h : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
        rw [h]; exact (hinv_step_r (k + 1)).symm
  have hstep_neg : ∀ a : ℤ, zpowWithInv u uInv (a - 1) = zpowWithInv u uInv a * uInv := by
    intro a
    cases a with
    | ofNat n =>
      cases n with
      | zero =>
        have h : (Int.ofNat 0 : ℤ) - 1 = -1 := rfl
        rw [h, zpowWithInv_neg_one]; change uInv = u ^ 0 * uInv; rw [pow_zero, one_mul]
      | succ k =>
        have h : (Int.ofNat (k + 1) : ℤ) - 1 = Int.ofNat k := by
          change ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ); omega
        rw [h]; exact (hu_step_r k).symm
    | negSucc n =>
      have h : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
      rw [h]; exact pow_succ uInv (n + 1)
  intro a b
  induction b using Int.induction_on with
  | zero => simp [zpowWithInv]
  | succ k ih =>
    have : a + ((k : ℤ) + 1) = (a + (k : ℤ)) + 1 := by omega
    rw [this, hstep_pos, ih, mul_assoc, ← hstep_pos]
  | pred k ih =>
    have : a + (-(k : ℤ) - 1) = (a + -(k : ℤ)) - 1 := by omega
    rw [this, hstep_neg, ih, mul_assoc, ← hstep_neg]

lemma zpowWithInv_comm {A : Type*} [Ring A] {u uInv v : A}
    (h1 : u * uInv = 1) (h2 : uInv * u = 1) (hc : u * v = v * u) :
    ∀ a : ℤ, zpowWithInv u uInv a * v = v * zpowWithInv u uInv a := by
  have hci : uInv * v = v * uInv := by
    calc uInv * v = uInv * (v * (u * uInv)) := by rw [h1, mul_one]
      _ = uInv * ((v * u) * uInv) := by rw [mul_assoc]
      _ = uInv * ((u * v) * uInv) := by rw [hc]
      _ = (uInv * u) * (v * uInv) := by simp only [mul_assoc]
      _ = v * uInv := by rw [h2, one_mul]
  intro a
  cases a with
  | ofNat n =>
    change u ^ n * v = v * u ^ n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hc, ← mul_assoc, ih, mul_assoc]
  | negSucc n =>
    change uInv ^ (n + 1) * v = v * uInv ^ (n + 1)
    induction (n + 1) with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hci, ← mul_assoc, ih, mul_assoc]

lemma single_eq_gen_prod (m : Monom4) (r : R) :
    single (ħ := ħ) m r =
    algebraMap R _ r * zpowWithInv X Xinv m.ax * Q ^ m.bq * P ^ m.cp * Z ^ m.dz := by
  have hX : ∀ a : ℤ, zpowWithInv (X : WeylA2InvXParam R ħ) Xinv a = single ⟨a, 0, 0, 0⟩ 1 := by
    intro a
    cases a with
    | ofNat n =>
      change (X : WeylA2InvXParam R ħ) ^ n = single ⟨(n : ℤ), 0, 0, 0⟩ 1
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', ih, X_mul_single]; rfl
    | negSucc n =>
      change (Xinv : WeylA2InvXParam R ħ) ^ (n + 1) = single ⟨Int.negSucc n, 0, 0, 0⟩ 1
      induction n with
      | zero => simp [Xinv]
      | succ k ih =>
        rw [pow_succ', ih, Xinv_mul_single]; rfl
  have hXQ : ∀ (a : ℤ) (b : ℕ),
      zpowWithInv (X : WeylA2InvXParam R ħ) Xinv a * Q ^ b = single ⟨a, b, 0, 0⟩ 1 := by
    intro a b
    induction b with
    | zero => simpa using hX a
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih]
      have hcomm : single (ħ := ħ) ⟨a, k, 0, 0⟩ 1 * Q = Q * single ⟨a, k, 0, 0⟩ 1 := by
        rw [← ih, mul_assoc, ← pow_succ, pow_succ', ← mul_assoc,
            zpowWithInv_comm X_mul_Xinv Xinv_mul_X comm_X_Q a, mul_assoc]
      rw [hcomm, Q_mul_single]
  have hXQP : ∀ (a : ℤ) (b c : ℕ),
      zpowWithInv (X : WeylA2InvXParam R ħ) Xinv a * Q ^ b * P ^ c = single ⟨a, b, c, 0⟩ 1 := by
    intro a b c
    induction c with
    | zero => simpa using hXQ a b
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, single_mul_P]
  have hXQPZ : ∀ (a : ℤ) (b c d : ℕ),
      zpowWithInv (X : WeylA2InvXParam R ħ) Xinv a * Q ^ b * P ^ c * Z ^ d =
      single ⟨a, b, c, d⟩ 1 := by
    intro a b c d
    induction d with
    | zero => simpa using hXQP a b c
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, single_mul_Z]
  calc single (ħ := ħ) m r
      = r • single m 1 := by rw [smul_single, mul_one]
    _ = algebraMap R _ r * (zpowWithInv X Xinv m.ax * Q ^ m.bq * P ^ m.cp * Z ^ m.dz) := by
        rw [hXQPZ, Algebra.smul_def]
    _ = algebraMap R _ r * zpowWithInv X Xinv m.ax * Q ^ m.bq * P ^ m.cp * Z ^ m.dz := by
        simp only [mul_assoc]

/-- The six canonical parameterized Weyl commutation relations in an `R`-algebra `A`. -/
structure WeylRelationsParam {A : Type*} [Ring A] [Algebra R A] (ħ : R)
    (X' Q' P' Z' : A) : Prop where
  bracket_P_X : P' * X' - X' * P' = algebraMap R A ħ
  bracket_Z_Q : Z' * Q' - Q' * Z' = algebraMap R A ħ
  comm_X_Q : X' * Q' = Q' * X'
  comm_P_Z : P' * Z' = Z' * P'
  comm_P_Q : P' * Q' = Q' * P'
  comm_Z_X : Z' * X' = X' * Z'

/-- Helper: `P'^c * X'^a = ∑_{k=0}^c C(c, k) (a)_k ħ^k X'^(a-k) P'^(c-k)` for all `a : ℤ`, `c : ℕ`
    when `X'` has two-sided inverse `Xinv'`. -/
lemma pow_P_mul_zpow_X {A : Type*} [Ring A] [Algebra R A]
    {X' Xinv' P' : A} (hX1 : X' * Xinv' = 1) (hX2 : Xinv' * X' = 1)
    (hPX : P' * X' - X' * P' = algebraMap R A ħ) :
    ∀ (c : ℕ) (a : ℤ),
      P' ^ c * zpowWithInv X' Xinv' a =
      ∑ k ∈ Finset.range (c + 1),
        algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a k : ℤ) * ħ ^ k) *
          zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k) := by
  have hP_X : P' * X' = X' * P' + algebraMap R A ħ := sub_eq_iff_eq_add'.mp hPX
  have hP_Xinv : P' * Xinv' = Xinv' * P' - algebraMap R A ħ * (Xinv' * Xinv') := by
    have h := congrArg (fun t => Xinv' * t * Xinv') hPX
    simp only [mul_sub, sub_mul, mul_assoc] at h
    rw [hX1, mul_one, ← mul_assoc Xinv' X', hX2, one_mul] at h
    have hcomm : Xinv' * (algebraMap R A ħ * Xinv') = algebraMap R A ħ * (Xinv' * Xinv') := by
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
    rw [hcomm] at h
    exact eq_sub_of_add_eq (by
      calc P' * Xinv' + algebraMap R A ħ * (Xinv' * Xinv')
          = P' * Xinv' + (Xinv' * P' - P' * Xinv') := by rw [← h]
        _ = Xinv' * P' := by abel)
  have hP_zpow : ∀ a : ℤ,
      P' * zpowWithInv X' Xinv' a =
      zpowWithInv X' Xinv' a * P' +
      algebraMap R A ((a : R) * ħ) * zpowWithInv X' Xinv' (a - 1) := by
    intro a
    induction a using Int.induction_on with
    | zero => simp [zpowWithInv]
    | succ n ih =>
      have h1 : zpowWithInv X' Xinv' ((n : ℤ) + 1) = zpowWithInv X' Xinv' (n : ℤ) * X' := by
        rw [zpowWithInv_add hX1 hX2, zpowWithInv_one]
      rw [h1, ← mul_assoc, ih, add_mul, mul_assoc, hP_X, mul_add]
      have h2 : zpowWithInv X' Xinv' ((n : ℤ) - 1) * X' = zpowWithInv X' Xinv' (n : ℤ) := by
        have := (zpowWithInv_add hX1 hX2 ((n : ℤ) - 1) 1).symm
        simpa [zpowWithInv_one, sub_add_cancel] using this
      have h3 : ((n : ℤ) + 1) - 1 = (n : ℤ) := by omega
      rw [h3, mul_assoc _ (zpowWithInv X' Xinv' _), h2]
      have h4 : zpowWithInv X' Xinv' (n : ℤ) * algebraMap R A ħ =
          algebraMap R A ħ * zpowWithInv X' Xinv' (n : ℤ) := (Algebra.commutes _ _).symm
      have h5 : algebraMap R A (((((n : ℤ) + 1) : ℤ) : R) * ħ) =
          algebraMap R A (((n : ℤ) : R) * ħ) + algebraMap R A ħ := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [h4, h5, add_mul, ← mul_assoc]; abel
    | pred n ih =>
      have h1 : zpowWithInv X' Xinv' (-(n : ℤ) - 1) = zpowWithInv X' Xinv' (-(n : ℤ)) * Xinv' := by
        have := zpowWithInv_add hX1 hX2 (-(n : ℤ)) (-1)
        simpa [zpowWithInv_neg_one, sub_eq_add_neg] using this
      rw [h1, ← mul_assoc, ih, add_mul, mul_assoc, hP_Xinv, mul_sub]
      have h2 : zpowWithInv X' Xinv' (-(n : ℤ) - 1) * Xinv' =
          zpowWithInv X' Xinv' (-(n : ℤ) - 1 - 1) := by
        have := (zpowWithInv_add hX1 hX2 (-(n : ℤ) - 1) (-1)).symm
        simpa [zpowWithInv_neg_one, sub_eq_add_neg] using this
      have h3 : zpowWithInv X' Xinv' (-(n : ℤ)) * (algebraMap R A ħ * (Xinv' * Xinv')) =
          algebraMap R A ħ * zpowWithInv X' Xinv' (-(n : ℤ) - 1 - 1) := by
        rw [← mul_assoc, ← Algebra.commutes, mul_assoc, ← mul_assoc (zpowWithInv X' Xinv' _), ← h1, h2]
      rw [h3, mul_assoc _ (zpowWithInv X' Xinv' _), h2]
      have h5 : algebraMap R A ((((-(n : ℤ) - 1) : ℤ) : R) * ħ) =
          algebraMap R A (((-(n : ℤ) : ℤ) : R) * ħ) - algebraMap R A ħ := by
        rw [← map_sub]; congr 1; push_cast; ring
      rw [h5, sub_mul, ← mul_assoc]; abel
  intro c
  induction c with
  | zero => intro a; simp [fallingFact]
  | succ c ih =>
    intro a
    rw [pow_succ', mul_assoc, ih a, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (c + 1),
        P' * (algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a k : ℤ) * ħ ^ k) *
              zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k)) =
        algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a k : ℤ) * ħ ^ k) *
          zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k + 1) +
        algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a (k + 1) : ℤ) * ħ ^ (k + 1)) *
          zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c - k) := by
      intro k _
      set coeff := algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a k : ℤ) * ħ ^ k)
      calc P' * (coeff * zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k))
          = coeff * ((P' * zpowWithInv X' Xinv' (a - (k : ℤ))) * P' ^ (c - k)) := by
            rw [← mul_assoc, ← mul_assoc]
            have hc : P' * coeff = coeff * P' := (Algebra.commutes _ _).symm
            rw [hc]; simp only [mul_assoc]
        _ = coeff * ((zpowWithInv X' Xinv' (a - (k : ℤ)) * P' +
              algebraMap R A (((a - (k : ℤ)) : R) * ħ) *
                zpowWithInv X' Xinv' (a - (k : ℤ) - 1)) * P' ^ (c - k)) := by
            rw [hP_zpow]; push_cast; rfl
        _ = coeff * zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k + 1) +
            (coeff * algebraMap R A (((a - (k : ℤ)) : R) * ħ)) *
              zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c - k) := by
            rw [add_mul, mul_add, mul_assoc (zpowWithInv X' Xinv' _), ← pow_succ']
            have hsub : a - (k : ℤ) - 1 = a - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hsub]; simp only [mul_assoc]
        _ = _ := by
            congr 1
            congr 2
            simp only [coeff, ← map_mul]
            congr 1
            rw [fallingFact_succ, pow_succ]
            push_cast
            ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, fallingFact_zero, pow_zero,
               Nat.cast_zero, sub_zero, Nat.sub_zero]
    have hsplit :
        ∑ k ∈ Finset.range (c + 1),
          algebraMap R A (((Nat.choose (c + 1) (k + 1) : ℤ) * fallingFact a (k + 1) : ℤ) *
            ħ ^ (k + 1)) *
            zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (c + 1),
          algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a (k + 1) : ℤ) * ħ ^ (k + 1)) *
            zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c - k)) +
        (∑ k ∈ Finset.range (c + 1),
          algebraMap R A (((Nat.choose c (k + 1) : ℤ) * fallingFact a (k + 1) : ℤ) *
            ħ ^ (k + 1)) *
            zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
      have hadd :
          algebraMap R A (((((c.choose k + c.choose (k + 1) : ℕ) : ℤ) *
              fallingFact a (k + 1) : ℤ) : R) * ħ ^ (k + 1)) =
          algebraMap R A (((c.choose k : ℤ) * fallingFact a (k + 1) : ℤ) * ħ ^ (k + 1)) +
          algebraMap R A (((c.choose (k + 1) : ℤ) * fallingFact a (k + 1) : ℤ) * ħ ^ (k + 1)) := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [hadd, add_mul, add_mul]
    rw [hsplit]
    have hshift :
        ∑ k ∈ Finset.range (c + 1),
          algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a k : ℤ) * ħ ^ k) *
            zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k + 1) =
        algebraMap R A (1 : R) * zpowWithInv X' Xinv' a * P' ^ (c + 1) +
        ∑ k ∈ Finset.range (c + 1),
          algebraMap R A (((Nat.choose c (k + 1) : ℤ) * fallingFact a (k + 1) : ℤ) *
            ħ ^ (k + 1)) *
            zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c - k) := by
      conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self c)]
      simp only [Nat.cast_zero, zero_mul, Int.cast_zero, map_zero, add_zero]
      conv_lhs => rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, fallingFact_zero, pow_zero,
                 Nat.cast_zero, sub_zero, Nat.sub_zero, Int.cast_one, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkc : k < c := Finset.mem_range.mp hk
      have hsub : c - (k + 1) + 1 = c - k := by omega
      rw [hsub]
    rw [hshift]
    simp only [Int.cast_one, mul_one]
    abel

/-- Helper: `Z'^d * Q'^b = ∑_{l=0}^d C(d, l) (b)_l ħ^l Q'^(b-l) Z'^(d-l)` for all `b, d : ℕ`
    (no inverse of `Q'` needed!). -/
lemma pow_Z_mul_pow_Q {A : Type*} [Ring A] [Algebra R A]
    {Q' Z' : A} (hZQ : Z' * Q' - Q' * Z' = algebraMap R A ħ) :
    ∀ (d b : ℕ),
      Z' ^ d * Q' ^ b =
      ∑ l ∈ Finset.range (d + 1),
        algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) l : ℤ) * ħ ^ l) *
          Q' ^ (b - l) * Z' ^ (d - l) := by
  have hZ_Q : Z' * Q' = Q' * Z' + algebraMap R A ħ := sub_eq_iff_eq_add'.mp hZQ
  have hZ_pow : ∀ b : ℕ,
      Z' * Q' ^ b =
      Q' ^ b * Z' + algebraMap R A ((b : R) * ħ) * Q' ^ (b - 1) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, hZ_Q, mul_add]
      have hcomm : Q' ^ b * algebraMap R A ħ = algebraMap R A ħ * Q' ^ b :=
        (Algebra.commutes _ _).symm
      rw [hcomm, Nat.add_sub_cancel]
      cases b with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, mul_assoc _ (Q' ^ k), ← pow_succ]
        have hadd : algebraMap R A (((k + 1 + 1 : ℕ) : R) * ħ) =
            algebraMap R A (((k + 1 : ℕ) : R) * ħ) + algebraMap R A ħ := by
          rw [← map_add]; congr 1; push_cast; ring
        rw [hadd, add_mul, ← mul_assoc]; abel
  intro d
  induction d with
  | zero => intro b; simp [fallingFact]
  | succ d ih =>
    intro b
    rw [pow_succ', mul_assoc, ih b, Finset.mul_sum]
    have hterm : ∀ l ∈ Finset.range (d + 1),
        Z' * (algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) l : ℤ) * ħ ^ l) *
              Q' ^ (b - l) * Z' ^ (d - l)) =
        algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) l : ℤ) * ħ ^ l) *
          Q' ^ (b - l) * Z' ^ (d - l + 1) +
        algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) * ħ ^ (l + 1)) *
          Q' ^ (b - (l + 1)) * Z' ^ (d - l) := by
      intro l _
      set coeff := algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) l : ℤ) * ħ ^ l)
      calc Z' * (coeff * Q' ^ (b - l) * Z' ^ (d - l))
          = coeff * ((Z' * Q' ^ (b - l)) * Z' ^ (d - l)) := by
            rw [← mul_assoc, ← mul_assoc]
            have hc : Z' * coeff = coeff * Z' := (Algebra.commutes _ _).symm
            rw [hc]; simp only [mul_assoc]
        _ = coeff * ((Q' ^ (b - l) * Z' +
              algebraMap R A (((b - l : ℕ) : R) * ħ) * Q' ^ (b - l - 1)) * Z' ^ (d - l)) := by
            rw [hZ_pow]
        _ = coeff * Q' ^ (b - l) * Z' ^ (d - l + 1) +
            (coeff * algebraMap R A (((b - l : ℕ) : R) * ħ)) *
              Q' ^ (b - (l + 1)) * Z' ^ (d - l) := by
            rw [add_mul, mul_add, mul_assoc (Q' ^ (b - l)), ← pow_succ', Nat.sub_sub]
            simp only [mul_assoc]
        _ = _ := by
            congr 1
            by_cases hbl : b < l
            · have hf1 : fallingFact (b : ℤ) l = 0 := fallingFact_nat_eq_zero_of_lt b l hbl
              have hf2 : fallingFact (b : ℤ) (l + 1) = 0 :=
                fallingFact_nat_eq_zero_of_lt b (l + 1) (by omega)
              simp [coeff, hf1, hf2]
            · have hlb : l ≤ b := Nat.le_of_not_lt hbl
              congr 2
              simp only [coeff, ← map_mul]
              congr 1
              rw [fallingFact_succ, pow_succ, Nat.cast_sub hlb]
              push_cast
              ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, fallingFact_zero, pow_zero,
               Nat.sub_zero]
    have hsplit :
        ∑ l ∈ Finset.range (d + 1),
          algebraMap R A (((Nat.choose (d + 1) (l + 1) : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) *
            ħ ^ (l + 1)) *
            Q' ^ (b - (l + 1)) * Z' ^ (d + 1 - (l + 1)) =
        (∑ l ∈ Finset.range (d + 1),
          algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) * ħ ^ (l + 1)) *
            Q' ^ (b - (l + 1)) * Z' ^ (d - l)) +
        (∑ l ∈ Finset.range (d + 1),
          algebraMap R A (((Nat.choose d (l + 1) : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) *
            ħ ^ (l + 1)) *
            Q' ^ (b - (l + 1)) * Z' ^ (d - l)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
      have hadd :
          algebraMap R A (((((d.choose l + d.choose (l + 1) : ℕ) : ℤ) *
              fallingFact (b : ℤ) (l + 1) : ℤ) : R) * ħ ^ (l + 1)) =
          algebraMap R A (((d.choose l : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) * ħ ^ (l + 1)) +
          algebraMap R A (((d.choose (l + 1) : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) * ħ ^ (l + 1)) := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [hadd, add_mul, add_mul]
    rw [hsplit]
    have hshift :
        ∑ l ∈ Finset.range (d + 1),
          algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) l : ℤ) * ħ ^ l) *
            Q' ^ (b - l) * Z' ^ (d - l + 1) =
        algebraMap R A (1 : R) * Q' ^ b * Z' ^ (d + 1) +
        ∑ l ∈ Finset.range (d + 1),
          algebraMap R A (((Nat.choose d (l + 1) : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) *
            ħ ^ (l + 1)) *
            Q' ^ (b - (l + 1)) * Z' ^ (d - l) := by
      conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)]
      simp only [Nat.cast_zero, zero_mul, Int.cast_zero, map_zero, add_zero]
      conv_lhs => rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, fallingFact_zero, pow_zero,
                 Nat.sub_zero, Int.cast_one, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hld : l < d := Finset.mem_range.mp hl
      have hsub : d - (l + 1) + 1 = d - l := by omega
      rw [hsub]
    rw [hshift]
    simp only [Int.cast_one, mul_one]
    abel

/-- Universal property of `WeylA2InvXParam R ħ = A₂(R; ħ)[x⁻¹]`. -/
noncomputable def liftWeylA2InvXParam {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A)
    (hX1 : X' * Xinv' = 1) (hX2 : Xinv' * X' = 1)
    (hrel : WeylRelationsParam ħ X' Q' P' Z') :
    WeylA2InvXParam R ħ →ₐ[R] A := by
  let evalM : Monom4 → A := fun m =>
    zpowWithInv X' Xinv' m.ax * Q' ^ m.bq * P' ^ m.cp * Z' ^ m.dz
  let f : WeylA2InvXParam R ħ → A := fun F =>
    F.toFinsupp.sum fun m r => algebraMap R A r * evalM m
  have hf_zero : f 0 = 0 := by simp [f, Finsupp.sum]
  have hf_add : ∀ F G, f (F + G) = f F + f G := by
    intro F G; simp only [f, toFinsupp_add]
    refine Finsupp.sum_add_index' (fun _ => by simp) (fun m r₁ r₂ => ?_)
    rw [map_add, add_mul]
  have hf_smul : ∀ r F, f (r • F) = algebraMap R A r * f F := by
    intro r F; simp only [f, toFinsupp_smul]
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    unfold Finsupp.sum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only; rw [smul_eq_mul, map_mul, mul_assoc]
  have hf_single : ∀ m r, f (single m r) = algebraMap R A r * evalM m := by
    intro m r; simp [f, Finsupp.sum_single_index]
  have hf_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → WeylA2InvXParam R ħ),
      f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
    intro ι s g; classical
    induction s using Finset.induction_on with
    | empty => simp [hf_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, hf_add, ih]
  have hcomm_pow : ∀ {u v : A} (_ : u * v = v * u) (n : ℕ), u * v ^ n = v ^ n * u := by
    intro u v hc n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc, ← mul_assoc]
  have hcomm_pows : ∀ {u v : A} (_ : u * v = v * u) (m n : ℕ), u ^ m * v ^ n = v ^ n * u ^ m := by
    intro u v hc m n
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hcomm_pow hc n, ← mul_assoc, ih, mul_assoc]
  have heval_mul : ∀ m₁ m₂ : Monom4,
      f (mulMonom ħ m₁ m₂) = evalM m₁ * evalM m₂ := by
    intro m₁ m₂
    have hZ_X : ∀ a : ℤ, Z' ^ m₁.dz * zpowWithInv X' Xinv' a =
        zpowWithInv X' Xinv' a * Z' ^ m₁.dz := by
      intro a
      exact (zpowWithInv_comm hX1 hX2 (hcomm_pow hrel.comm_Z_X.symm m₁.dz) a).symm
    have hP_Q : P' ^ m₁.cp * Q' ^ m₂.bq = Q' ^ m₂.bq * P' ^ m₁.cp :=
      hcomm_pows hrel.comm_P_Q m₁.cp m₂.bq
    have hP_Z : ∀ (c d : ℕ), P' ^ c * Z' ^ d = Z' ^ d * P' ^ c :=
      fun c d => hcomm_pows hrel.comm_P_Z c d
    have hX_Q : ∀ (a : ℤ) (b : ℕ), zpowWithInv X' Xinv' a * Q' ^ b =
        Q' ^ b * zpowWithInv X' Xinv' a := by
      intro a b
      exact zpowWithInv_comm hX1 hX2 (hcomm_pow hrel.comm_X_Q b) a
    -- Reorder evalM m₁ * evalM m₂ into normal order:
    have hreord :
        evalM m₁ * evalM m₂ =
        zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq *
          (P' ^ m₁.cp * zpowWithInv X' Xinv' m₂.ax) *
          (Z' ^ m₁.dz * Q' ^ m₂.bq) * P' ^ m₂.cp * Z' ^ m₂.dz := by
      simp only [evalM]
      calc zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp * Z' ^ m₁.dz *
            (zpowWithInv X' Xinv' m₂.ax * Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz)
          = zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp *
            (Z' ^ m₁.dz * zpowWithInv X' Xinv' m₂.ax) * Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz := by
              simp only [mul_assoc]
        _ = zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp *
            (zpowWithInv X' Xinv' m₂.ax * Z' ^ m₁.dz) * Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz := by
              rw [hZ_X]
        _ = _ := by simp only [mul_assoc]
    rw [hreord, pow_P_mul_zpow_X hX1 hX2 hrel.bracket_P_X,
        pow_Z_mul_pow_Q hrel.bracket_Z_Q]
    unfold mulMonom
    rw [hf_sum]
    simp_rw [hf_sum, hf_single]
    conv_rhs =>
      rw [Finset.mul_sum (s := Finset.range (m₁.cp + 1)), Finset.sum_mul, Finset.sum_mul,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs =>
      rw [Finset.mul_sum (s := Finset.range (m₁.dz + 1)), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [evalM, Monom4.shift, pbwCoeff]
    set ck : R := ((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k : ℤ) * ħ ^ k
    set cl : R := ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l : ℤ) * ħ ^ l
    have hcoeff :
        algebraMap R A ((((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
          ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l) : ℤ) : R) * ħ ^ (k + l)) =
        algebraMap R A ck * algebraMap R A cl := by
      rw [← map_mul]; congr 1; simp only [ck, cl, pow_add]; push_cast; ring
    rw [hcoeff]
    have hXa : zpowWithInv X' Xinv' (m₁.ax + m₂.ax - (k : ℤ)) =
        zpowWithInv X' Xinv' m₁.ax * zpowWithInv X' Xinv' (m₂.ax - (k : ℤ)) := by
      have : m₁.ax + m₂.ax - (k : ℤ) = m₁.ax + (m₂.ax - (k : ℤ)) := by ring
      rw [this, zpowWithInv_add hX1 hX2]
    have hQb : Q' ^ (m₁.bq + (m₂.bq - l)) = Q' ^ m₁.bq * Q' ^ (m₂.bq - l) := pow_add _ _ _
    have hPc : P' ^ (m₁.cp - k + m₂.cp) = P' ^ (m₁.cp - k) * P' ^ m₂.cp := pow_add _ _ _
    have hZd : Z' ^ (m₁.dz - l + m₂.dz) = Z' ^ (m₁.dz - l) * Z' ^ m₂.dz := pow_add _ _ _
    rw [hXa, hQb, hPc, hZd]
    have hQ_X : Q' ^ m₁.bq * zpowWithInv X' Xinv' (m₂.ax - (k : ℤ)) =
        zpowWithInv X' Xinv' (m₂.ax - (k : ℤ)) * Q' ^ m₁.bq := (hX_Q _ _).symm
    have hP_Q' : P' ^ (m₁.cp - k) * Q' ^ (m₂.bq - l) = Q' ^ (m₂.bq - l) * P' ^ (m₁.cp - k) :=
      hcomm_pows hrel.comm_P_Q _ _
    have hZ_P' : Z' ^ (m₁.dz - l) * P' ^ m₂.cp = P' ^ m₂.cp * Z' ^ (m₁.dz - l) :=
      (hP_Z _ _).symm
    -- Pull central algebraMap scalars to the front on RHS and reorder commuting powers:
    symm
    calc zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq *
          (algebraMap R A ck * zpowWithInv X' Xinv' (m₂.ax - (k : ℤ)) * P' ^ (m₁.cp - k)) *
          (algebraMap R A cl * Q' ^ (m₂.bq - l) * Z' ^ (m₁.dz - l)) * P' ^ m₂.cp * Z' ^ m₂.dz
        = algebraMap R A ck * algebraMap R A cl *
          (zpowWithInv X' Xinv' m₁.ax * (Q' ^ m₁.bq * zpowWithInv X' Xinv' (m₂.ax - (k : ℤ))) *
            (P' ^ (m₁.cp - k) * Q' ^ (m₂.bq - l)) * (Z' ^ (m₁.dz - l) * P' ^ m₂.cp) * Z' ^ m₂.dz) := by
          have hc1 : ∀ t : A, t * algebraMap R A ck = algebraMap R A ck * t :=
            fun t => (Algebra.commutes _ _).symm
          have hc2 : ∀ t : A, t * algebraMap R A cl = algebraMap R A cl * t :=
            fun t => (Algebra.commutes _ _).symm
          have hpull : ∀ u v : A, u * (algebraMap R A cl * v) = algebraMap R A cl * (u * v) := by
            intro u v; rw [← mul_assoc, hc2 u, mul_assoc]
          simp only [← mul_assoc]
          rw [hc1 (zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq)]
          simp only [mul_assoc, hpull]
      _ = algebraMap R A ck * algebraMap R A cl *
          (zpowWithInv X' Xinv' m₁.ax * (zpowWithInv X' Xinv' (m₂.ax - (k : ℤ)) * Q' ^ m₁.bq) *
            (Q' ^ (m₂.bq - l) * P' ^ (m₁.cp - k)) * (P' ^ m₂.cp * Z' ^ (m₁.dz - l)) * Z' ^ m₂.dz) := by
          rw [hQ_X, hP_Q', hZ_P']
      _ = _ := by simp only [mul_assoc]
  exact
    { toFun := f
      map_one' := by simp [one_def, hf_single, evalM, Monom4.one, zpowWithInv]
      map_zero' := hf_zero
      map_add' := hf_add
      map_mul' := fun F G => by
        conv_lhs => rw [eq_sum_single F, eq_sum_single G]
        conv_rhs => rw [eq_sum_single F, eq_sum_single G]
        unfold Finsupp.sum
        dsimp only
        rw [Finset.sum_mul, hf_sum, hf_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, hf_sum, hf_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [single_mul_single, hf_smul, heval_mul, hf_single, hf_single, map_mul]
        have hc : evalM m₁ * algebraMap R A (G.toFinsupp m₂) =
            algebraMap R A (G.toFinsupp m₂) * evalM m₁ := (Algebra.commutes _ _).symm
        calc algebraMap R A (F.toFinsupp m₁) * algebraMap R A (G.toFinsupp m₂) *
              (evalM m₁ * evalM m₂)
            = algebraMap R A (F.toFinsupp m₁) * (algebraMap R A (G.toFinsupp m₂) * evalM m₁) *
              evalM m₂ := by simp only [mul_assoc]
          _ = algebraMap R A (F.toFinsupp m₁) * (evalM m₁ * algebraMap R A (G.toFinsupp m₂)) *
              evalM m₂ := by rw [hc]
          _ = _ := by simp only [mul_assoc]
      commutes' := fun r => by
        change f (single Monom4.one r) = algebraMap R A r
        simp [hf_single, evalM, Monom4.one, zpowWithInv] }

@[simp] lemma liftWeylA2InvXParam_X {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A) (hX1 hX2 hrel) :
    liftWeylA2InvXParam (ħ := ħ) X' Xinv' Q' P' Z' hX1 hX2 hrel X = X' := by
  simp [liftWeylA2InvXParam, X, Finsupp.sum_single_index, zpowWithInv]

@[simp] lemma liftWeylA2InvXParam_Xinv {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A) (hX1 hX2 hrel) :
    liftWeylA2InvXParam (ħ := ħ) X' Xinv' Q' P' Z' hX1 hX2 hrel Xinv = Xinv' := by
  simp [liftWeylA2InvXParam, Xinv, Finsupp.sum_single_index, zpowWithInv_neg_one]

@[simp] lemma liftWeylA2InvXParam_Q {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A) (hX1 hX2 hrel) :
    liftWeylA2InvXParam (ħ := ħ) X' Xinv' Q' P' Z' hX1 hX2 hrel Q = Q' := by
  simp [liftWeylA2InvXParam, Q, Finsupp.sum_single_index, zpowWithInv]

@[simp] lemma liftWeylA2InvXParam_P {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A) (hX1 hX2 hrel) :
    liftWeylA2InvXParam (ħ := ħ) X' Xinv' Q' P' Z' hX1 hX2 hrel P = P' := by
  simp [liftWeylA2InvXParam, P, Finsupp.sum_single_index, zpowWithInv]

@[simp] lemma liftWeylA2InvXParam_Z {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A) (hX1 hX2 hrel) :
    liftWeylA2InvXParam (ħ := ħ) X' Xinv' Q' P' Z' hX1 hX2 hrel Z = Z' := by
  simp [liftWeylA2InvXParam, Z, Finsupp.sum_single_index, zpowWithInv]

/-- Two `R`-algebra homomorphisms from `WeylA2InvXParam R ħ` agreeing on `X, Q, P, Z` are equal. -/
theorem algHom_ext_gens {A : Type*} [Ring A] [Algebra R A]
    (f g : WeylA2InvXParam R ħ →ₐ[R] A)
    (hX : f X = g X) (hQ : f Q = g Q) (hP : f P = g P) (hZ : f Z = g Z) : f = g := by
  have hXinv : f Xinv = g Xinv := by
    have h1 : f X * f Xinv = 1 := by rw [← map_mul, X_mul_Xinv, map_one]
    have h2 : g Xinv * g X = 1 := by rw [← map_mul, Xinv_mul_X, map_one]
    calc f Xinv = 1 * f Xinv := (one_mul _).symm
      _ = (g Xinv * g X) * f Xinv := by rw [h2]
      _ = g Xinv * (f X * f Xinv) := by rw [mul_assoc, hX]
      _ = g Xinv := by rw [h1, mul_one]
  have hzpow : ∀ a : ℤ, f (zpowWithInv X Xinv a) = g (zpowWithInv X Xinv a) := by
    intro a; cases a with
    | ofNat n => simp [zpowWithInv, map_pow, hX]
    | negSucc n => simp [zpowWithInv, map_pow, hXinv]
  ext F
  conv_lhs => rw [eq_sum_single F]
  conv_rhs => rw [eq_sum_single F]
  unfold Finsupp.sum
  dsimp only
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [single_eq_gen_prod]
  simp only [map_mul, map_pow, AlgHom.commutes, hzpow, hQ, hP, hZ]

end GeneratorsAndUniversalProperty

end

end WeylA2InvXParam

/-! ### Section 3: Canonical Polynomial Second Weyl Algebra `WeylA2 K` and `WeylA2Formal K` -/

/-- PBW basis monomial `x^a q^b p^c z^d` in the polynomial second Weyl algebra `A₂(R; ħ)`
    with strictly nonnegative exponents `a, b, c, d ∈ ℕ`. -/
@[ext]
structure PolyMonom4 where
  ax : ℕ
  bq : ℕ
  cp : ℕ
  dz : ℕ
  deriving DecidableEq, Repr

namespace PolyMonom4

def one : PolyMonom4 := ⟨0, 0, 0, 0⟩

def toMonom4 (m : PolyMonom4) : Monom4 := ⟨(m.ax : ℤ), m.bq, m.cp, m.dz⟩

lemma toMonom4_injective : Function.Injective toMonom4 := by
  intro m₁ m₂ h
  simp only [toMonom4, Monom4.mk.injEq, Int.ofNat_inj] at h
  exact PolyMonom4.ext h.1 h.2.1 h.2.2.1 h.2.2.2

def shift (m₁ m₂ : PolyMonom4) (k l : ℕ) : PolyMonom4 :=
  { ax := m₁.ax + (m₂.ax - k)
    bq := m₁.bq + (m₂.bq - l)
    cp := m₁.cp - k + m₂.cp
    dz := m₁.dz - l + m₂.dz }

def momDeg (m : PolyMonom4) : ℕ := m.cp + m.dz
def totalDeg (m : PolyMonom4) : ℕ := m.ax + m.bq + m.cp + m.dz

end PolyMonom4

/-- Parameterized polynomial second Weyl algebra `A₂(R; ħ)` with PBW basis `PolyMonom4` (`ℕ⁴`). -/
structure WeylA2Param (R : Type*) [CommRing R] (ħ : R) where
  toFinsupp : PolyMonom4 →₀ R

/-- The **canonical** polynomial second Weyl algebra `A₂(K)` over a commutative ring `K`
    with PBW basis `{x^a q^b p^c z^d : a, b, c, d ∈ ℕ}` and `[P, X] = 1`, `[Z, Q] = 1`. -/
abbrev WeylA2 (K : Type*) [CommRing K] := WeylA2Param K (1 : K)

/-- The formal-`ħ` polynomial deformation `A₂(K[ħ])` with `[P, X] = ħ`, `[Z, Q] = ħ`. -/
abbrev WeylA2Formal (K : Type*) [CommRing K] :=
  WeylA2Param (Polynomial K) (Polynomial.X : Polynomial K)

/-- The canonical single-variable Ore localization `A₂(K)[x⁻¹]` at `ħ = 1`. -/
abbrev WeylA2InvX (K : Type*) [CommRing K] := WeylA2InvXParam K (1 : K)

namespace WeylA2Param

noncomputable section

section RingStructure

variable {R : Type*} [CommRing R] {ħ : R}

@[ext]
theorem ext {A B : WeylA2Param R ħ} (h : ∀ m, A.toFinsupp m = B.toFinsupp m) : A = B := by
  cases A; cases B; congr 1; ext m; exact h m

def coeff (A : WeylA2Param R ħ) (m : PolyMonom4) : R := A.toFinsupp m

def single (m : PolyMonom4) (r : R) : WeylA2Param R ħ := ⟨Finsupp.single m r⟩

@[simp] lemma toFinsupp_single (m : PolyMonom4) (r : R) :
    (single (ħ := ħ) m r).toFinsupp = Finsupp.single m r := rfl

@[simp] lemma coeff_single (m m' : PolyMonom4) (r : R) :
    (single (ħ := ħ) m r).coeff m' = if m = m' then r else 0 := by
  unfold coeff single; exact Finsupp.single_apply

@[simp] lemma coeff_single_self (m : PolyMonom4) (r : R) :
    (single (ħ := ħ) m r).coeff m = r := by simp [coeff_single]

instance : Zero (WeylA2Param R ħ) := ⟨⟨0⟩⟩
instance : Add (WeylA2Param R ħ) := ⟨fun A B => ⟨A.toFinsupp + B.toFinsupp⟩⟩
instance : Neg (WeylA2Param R ħ) := ⟨fun A => ⟨-A.toFinsupp⟩⟩
instance : Sub (WeylA2Param R ħ) := ⟨fun A B => ⟨A.toFinsupp - B.toFinsupp⟩⟩

instance : AddCommGroup (WeylA2Param R ħ) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  add_assoc a b c := by ext m; exact add_assoc _ _ _
  zero_add a := by ext m; exact zero_add _
  add_zero a := by ext m; exact add_zero _
  neg_add_cancel a := by ext m; exact neg_add_cancel _
  add_comm a b := by ext m; exact add_comm _ _
  sub_eq_add_neg a b := by ext m; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module R (WeylA2Param R ħ) where
  smul r A := ⟨r • A.toFinsupp⟩
  one_smul a := by ext m; change ((1 : R) • a.toFinsupp) m = a.toFinsupp m; simp
  mul_smul r s a := by
    ext m; change ((r * s) • a.toFinsupp) m = (r • (s • a.toFinsupp)) m; simp [mul_smul]
  smul_zero r := by ext m; change (r • (0 : PolyMonom4 →₀ R)) m = (0 : PolyMonom4 →₀ R) m; simp
  smul_add r a b := by
    ext m; change (r • (a.toFinsupp + b.toFinsupp)) m = (r • a.toFinsupp + r • b.toFinsupp) m
    simp [smul_add]
  add_smul r s a := by
    ext m; change ((r + s) • a.toFinsupp) m = (r • a.toFinsupp + s • a.toFinsupp) m
    simp [add_smul]
  zero_smul a := by ext m; change ((0 : R) • a.toFinsupp) m = (0 : PolyMonom4 →₀ R) m; simp

@[simp] lemma toFinsupp_zero : (0 : WeylA2Param R ħ).toFinsupp = 0 := rfl
@[simp] lemma toFinsupp_add (A B : WeylA2Param R ħ) :
    (A + B).toFinsupp = A.toFinsupp + B.toFinsupp := rfl
@[simp] lemma toFinsupp_neg (A : WeylA2Param R ħ) : (-A).toFinsupp = -A.toFinsupp := rfl
@[simp] lemma toFinsupp_sub (A B : WeylA2Param R ħ) :
    (A - B).toFinsupp = A.toFinsupp - B.toFinsupp := rfl
@[simp] lemma toFinsupp_smul (r : R) (A : WeylA2Param R ħ) :
    (r • A).toFinsupp = r • A.toFinsupp := rfl

@[simp] lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → WeylA2Param R ħ) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma coeff_zero (m : PolyMonom4) : (0 : WeylA2Param R ħ).coeff m = 0 := rfl
@[simp] lemma coeff_add (A B : WeylA2Param R ħ) (m : PolyMonom4) :
    (A + B).coeff m = A.coeff m + B.coeff m := rfl
@[simp] lemma coeff_sub (A B : WeylA2Param R ħ) (m : PolyMonom4) :
    (A - B).coeff m = A.coeff m - B.coeff m := rfl
@[simp] lemma coeff_smul (r : R) (A : WeylA2Param R ħ) (m : PolyMonom4) :
    (r • A).coeff m = r * A.coeff m := by unfold coeff; simp
@[simp] lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → WeylA2Param R ħ) (m : PolyMonom4) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  unfold coeff; rw [toFinsupp_sum, Finsupp.finsetSum_apply]

@[simp] lemma single_zero (m : PolyMonom4) : single (ħ := ħ) m (0 : R) = 0 := by
  ext m'; simp [single]

lemma single_add (m : PolyMonom4) (r s : R) :
    single (ħ := ħ) m (r + s) = single m r + single m s := by
  ext m'; simp [single, Finsupp.single_add]

lemma smul_single (r s : R) (m : PolyMonom4) :
    r • single (ħ := ħ) m s = single m (r * s) := by
  ext m'; simp [single, Finsupp.smul_single]

lemma eq_sum_single (A : WeylA2Param R ħ) :
    A = A.toFinsupp.sum fun m r => single m r := by
  ext m
  unfold Finsupp.sum
  rw [toFinsupp_sum, Finsupp.finsetSum_apply]
  change A.toFinsupp m = ∑ x ∈ A.toFinsupp.support, (Finsupp.single x (A.toFinsupp x)) m
  rw [← Finsupp.finsetSum_apply]
  exact congrArg (fun f => f m) (Finsupp.sum_single A.toFinsupp).symm

def pbwCoeff (m₁ m₂ : PolyMonom4) (k l : ℕ) : ℤ :=
  (Nat.choose m₁.cp k : ℤ) * fallingFact (m₂.ax : ℤ) k *
  ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l)

def mulMonom (ħ : R) (m₁ m₂ : PolyMonom4) : WeylA2Param R ħ :=
  ∑ k ∈ Finset.range (m₁.cp + 1), ∑ l ∈ Finset.range (m₁.dz + 1),
    single (PolyMonom4.shift m₁ m₂ k l) ((pbwCoeff m₁ m₂ k l : R) * ħ ^ (k + l))

def weylMul (A B : WeylA2Param R ħ) : WeylA2Param R ħ :=
  A.toFinsupp.sum fun m₁ r₁ => B.toFinsupp.sum fun m₂ r₂ => (r₁ * r₂) • mulMonom ħ m₁ m₂

def weylOne (ħ : R) : WeylA2Param R ħ := single PolyMonom4.one 1

/-- Canonical embedding `A₂(R; ħ) ↪ A₂(R; ħ)[x⁻¹]`. -/
def embedInvXFun (A : WeylA2Param R ħ) : WeylA2InvXParam R ħ :=
  ⟨A.toFinsupp.mapDomain PolyMonom4.toMonom4⟩

lemma embedInvXFun_injective : Function.Injective (embedInvXFun (R := R) (ħ := ħ)) := by
  intro A B h
  have h1 : A.toFinsupp.mapDomain PolyMonom4.toMonom4 = B.toFinsupp.mapDomain PolyMonom4.toMonom4 :=
    congrArg WeylA2InvXParam.toFinsupp h
  have h2 := Finsupp.mapDomain_injective PolyMonom4.toMonom4_injective h1
  ext m; exact congrArg (fun f => f m) h2

@[simp] lemma embedInvXFun_single (m : PolyMonom4) (r : R) :
    embedInvXFun (single (ħ := ħ) m r) = WeylA2InvXParam.single m.toMonom4 r := by
  ext u; simp [embedInvXFun, single, WeylA2InvXParam.single, Finsupp.mapDomain_single]

lemma embedInvXFun_zero : embedInvXFun (0 : WeylA2Param R ħ) = 0 := by
  ext u; simp [embedInvXFun]

lemma embedInvXFun_add (A B : WeylA2Param R ħ) :
    embedInvXFun (A + B) = embedInvXFun A + embedInvXFun B := by
  ext u; simp [embedInvXFun, Finsupp.mapDomain_add]

lemma embedInvXFun_smul (r : R) (A : WeylA2Param R ħ) :
    embedInvXFun (r • A) = r • embedInvXFun A := by
  ext u; simp [embedInvXFun, Finsupp.mapDomain_smul]

lemma embedInvXFun_sum {ι : Type*} (s : Finset ι) (g : ι → WeylA2Param R ħ) :
    embedInvXFun (∑ i ∈ s, g i) = ∑ i ∈ s, embedInvXFun (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embedInvXFun_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, embedInvXFun_add, ih]

lemma embedInvXFun_mulMonom (m₁ m₂ : PolyMonom4) :
    embedInvXFun (mulMonom ħ m₁ m₂) =
    WeylA2InvXParam.mulMonom ħ m₁.toMonom4 m₂.toMonom4 := by
  unfold mulMonom WeylA2InvXParam.mulMonom
  rw [embedInvXFun_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [embedInvXFun_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [embedInvXFun_single]
  by_cases hak : m₂.ax < k
  · have h0 : fallingFact (m₂.ax : ℤ) k = 0 := fallingFact_nat_eq_zero_of_lt m₂.ax k hak
    simp [pbwCoeff, WeylA2InvXParam.pbwCoeff, PolyMonom4.toMonom4, h0]
  · have hka : k ≤ m₂.ax := Nat.le_of_not_lt hak
    have hshift : (PolyMonom4.shift m₁ m₂ k l).toMonom4 =
        Monom4.shift m₁.toMonom4 m₂.toMonom4 k l := by
      unfold PolyMonom4.shift PolyMonom4.toMonom4 Monom4.shift
      simp only [Monom4.mk.injEq, and_true]
      rw [Nat.cast_add, Nat.cast_sub hka]; ring
    rw [hshift]
    rfl

lemma embedInvXFun_weylMul (A B : WeylA2Param R ħ) :
    embedInvXFun (weylMul A B) = embedInvXFun A * embedInvXFun B := by
  unfold weylMul
  change embedInvXFun (∑ m₁ ∈ A.toFinsupp.support, ∑ m₂ ∈ B.toFinsupp.support,
      (A.toFinsupp m₁ * B.toFinsupp m₂) • mulMonom ħ m₁ m₂) = _
  rw [embedInvXFun_sum]
  conv_rhs => rw [eq_sum_single A, eq_sum_single B]
  unfold Finsupp.sum
  rw [embedInvXFun_sum, embedInvXFun_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [embedInvXFun_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [embedInvXFun_smul, embedInvXFun_mulMonom, embedInvXFun_single, embedInvXFun_single,
      WeylA2InvXParam.single_mul_single]

instance instRing : Ring (WeylA2Param R ħ) where
  mul := weylMul
  one := weylOne ħ
  mul_assoc a b c := embedInvXFun_injective (by
    show embedInvXFun (weylMul (weylMul a b) c) = embedInvXFun (weylMul a (weylMul b c))
    simp only [embedInvXFun_weylMul, mul_assoc])
  one_mul a := embedInvXFun_injective (by
    show embedInvXFun (weylMul (weylOne ħ) a) = embedInvXFun a
    rw [embedInvXFun_weylMul, weylOne, embedInvXFun_single]; exact one_mul _)
  mul_one a := embedInvXFun_injective (by
    show embedInvXFun (weylMul a (weylOne ħ)) = embedInvXFun a
    rw [embedInvXFun_weylMul, weylOne, embedInvXFun_single]; exact mul_one _)
  left_distrib a b c := embedInvXFun_injective (by
    show embedInvXFun (weylMul a (b + c)) = embedInvXFun (weylMul a b + weylMul a c)
    simp only [embedInvXFun_weylMul, embedInvXFun_add, mul_add])
  right_distrib a b c := embedInvXFun_injective (by
    show embedInvXFun (weylMul (a + b) c) = embedInvXFun (weylMul a c + weylMul b c)
    simp only [embedInvXFun_weylMul, embedInvXFun_add, add_mul])
  zero_mul a := embedInvXFun_injective (by
    show embedInvXFun (weylMul 0 a) = embedInvXFun 0
    simp only [embedInvXFun_weylMul, embedInvXFun_zero, zero_mul])
  mul_zero a := embedInvXFun_injective (by
    show embedInvXFun (weylMul a 0) = embedInvXFun 0
    simp only [embedInvXFun_weylMul, embedInvXFun_zero, mul_zero])

lemma one_def : (1 : WeylA2Param R ħ) = single PolyMonom4.one 1 := rfl
lemma embedInvXFun_mul (A B : WeylA2Param R ħ) :
    embedInvXFun (A * B) = embedInvXFun A * embedInvXFun B := embedInvXFun_weylMul A B

instance instAlgebra : Algebra R (WeylA2Param R ħ) where
  algebraMap :=
    { toFun := fun r => single PolyMonom4.one r
      map_one' := rfl
      map_mul' := fun r s => embedInvXFun_injective (by
        rw [embedInvXFun_mul, embedInvXFun_single, embedInvXFun_single, embedInvXFun_single]
        exact map_mul (algebraMap R (WeylA2InvXParam R ħ)) r s)
      map_zero' := single_zero _
      map_add' := fun r s => single_add _ r s }
  commutes' := fun r A => embedInvXFun_injective (by
    change embedInvXFun (single PolyMonom4.one r * A) = embedInvXFun (A * single PolyMonom4.one r)
    rw [embedInvXFun_mul, embedInvXFun_mul, embedInvXFun_single]
    exact Algebra.commutes r (embedInvXFun A))
  smul_def' := fun r A => embedInvXFun_injective (by
    change embedInvXFun (r • A) = embedInvXFun (single PolyMonom4.one r * A)
    rw [embedInvXFun_smul, embedInvXFun_mul, embedInvXFun_single]
    exact Algebra.smul_def r (embedInvXFun A))

/-- Canonical injective `R`-algebra embedding `A₂(R; ħ) ↪ A₂(R; ħ)[x⁻¹]`. -/
def embedInvX : WeylA2Param R ħ →ₐ[R] WeylA2InvXParam R ħ where
  toFun := embedInvXFun
  map_one' := by simp [one_def, WeylA2InvXParam.one_def, PolyMonom4.toMonom4, PolyMonom4.one, Monom4.one]
  map_mul' := embedInvXFun_mul
  map_zero' := embedInvXFun_zero
  map_add' := embedInvXFun_add
  commutes' := fun r => by
    change embedInvXFun (single PolyMonom4.one r) = WeylA2InvXParam.single Monom4.one r
    simp [PolyMonom4.toMonom4, PolyMonom4.one, Monom4.one]

@[simp] lemma embedInvX_single (m : PolyMonom4) (r : R) :
    embedInvX (single (ħ := ħ) m r) = WeylA2InvXParam.single m.toMonom4 r :=
  embedInvXFun_single m r

lemma embedInvX_injective : Function.Injective (embedInvX (R := R) (ħ := ħ)) :=
  embedInvXFun_injective

/-- Functorial base-change `WeylA2Param R ħ₁ →+* WeylA2Param S ħ₂`. -/
def mapBaseHom {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S) (hf : f ħ₁ = ħ₂) :
    WeylA2Param R ħ₁ →+* WeylA2Param S ħ₂ where
  toFun A := ⟨A.toFinsupp.mapRange f f.map_zero⟩
  map_one' := by ext m; simp [one_def, single, Finsupp.mapRange_single]
  map_zero' := by ext m; simp
  map_add' A B := by ext m; simp
  map_mul' A B := by
    apply embedInvX_injective
    have hcomm : ∀ C : WeylA2Param R ħ₁,
        embedInvX ⟨C.toFinsupp.mapRange f f.map_zero⟩ =
        WeylA2InvXParam.mapBaseInvXHom f hf (embedInvX C) := by
      intro C
      conv_lhs => rw [eq_sum_single C]
      conv_rhs => rw [eq_sum_single C]
      unfold Finsupp.sum
      have hmr : (∑ m ∈ C.toFinsupp.support, single (ħ := ħ₁) m (C.toFinsupp m)).toFinsupp.mapRange f f.map_zero =
          ∑ m ∈ C.toFinsupp.support, (single (ħ := ħ₂) m (f (C.toFinsupp m))).toFinsupp := by
        ext u
        simp only [toFinsupp_sum, Finsupp.mapRange_apply, Finsupp.finsetSum_apply,
                   toFinsupp_single, Finsupp.single_apply]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
      change embedInvXFun ⟨(∑ m ∈ C.toFinsupp.support, single (ħ := ħ₁) m (C.toFinsupp m)).toFinsupp.mapRange f f.map_zero⟩ = _
      rw [hmr, ← toFinsupp_sum, embedInvXFun_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      change embedInvXFun (single m (f (C.toFinsupp m))) =
        WeylA2InvXParam.mapBaseInvXHom f hf (embedInvXFun (single m (C.toFinsupp m)))
      simp [WeylA2InvXParam.mapBaseInvXHom_single]
    rw [hcomm, map_mul, map_mul, map_mul, hcomm, hcomm]

@[simp] lemma mapBaseHom_single {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S}
    (f : R →+* S) (hf : f ħ₁ = ħ₂) (m : PolyMonom4) (r : R) :
    mapBaseHom f hf (single m r) = single m (f r) := by
  ext m'; simp [mapBaseHom, single, Finsupp.mapRange_single]

lemma embedInvX_mapBaseHom {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S}
    (f : R →+* S) (hf : f ħ₁ = ħ₂) (A : WeylA2Param R ħ₁) :
    embedInvX (mapBaseHom f hf A) = WeylA2InvXParam.mapBaseInvXHom f hf (embedInvX A) := by
  conv_lhs => rw [eq_sum_single A]
  conv_rhs => rw [eq_sum_single A]
  unfold Finsupp.sum
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mapBaseHom_single]
  change embedInvXFun (single m (f (A.toFinsupp m))) =
    WeylA2InvXParam.mapBaseInvXHom f hf (embedInvXFun (single m (A.toFinsupp m)))
  simp

end RingStructure

section GeneratorsAndLift

variable {R : Type*} [CommRing R] {ħ : R}

def X : WeylA2Param R ħ := single ⟨1, 0, 0, 0⟩ 1
def Q : WeylA2Param R ħ := single ⟨0, 1, 0, 0⟩ 1
def P : WeylA2Param R ħ := single ⟨0, 0, 1, 0⟩ 1
def Z : WeylA2Param R ħ := single ⟨0, 0, 0, 1⟩ 1

@[simp] lemma embedInvX_X : embedInvX (X : WeylA2Param R ħ) = WeylA2InvXParam.X :=
  embedInvXFun_single _ _
@[simp] lemma embedInvX_Q : embedInvX (Q : WeylA2Param R ħ) = WeylA2InvXParam.Q :=
  embedInvXFun_single _ _
@[simp] lemma embedInvX_P : embedInvX (P : WeylA2Param R ħ) = WeylA2InvXParam.P :=
  embedInvXFun_single _ _
@[simp] lemma embedInvX_Z : embedInvX (Z : WeylA2Param R ħ) = WeylA2InvXParam.Z :=
  embedInvXFun_single _ _

lemma bracket_P_X : (P : WeylA2Param R ħ) * X - X * P = algebraMap R _ ħ :=
  embedInvX_injective (by simp [WeylA2InvXParam.bracket_P_X])
lemma bracket_Z_Q : (Z : WeylA2Param R ħ) * Q - Q * Z = algebraMap R _ ħ :=
  embedInvX_injective (by simp [WeylA2InvXParam.bracket_Z_Q])
lemma comm_X_Q : (X : WeylA2Param R ħ) * Q = Q * X :=
  embedInvX_injective (by simp [WeylA2InvXParam.comm_X_Q])
lemma comm_P_Z : (P : WeylA2Param R ħ) * Z = Z * P :=
  embedInvX_injective (by simp [WeylA2InvXParam.comm_P_Z])
lemma comm_P_Q : (P : WeylA2Param R ħ) * Q = Q * P :=
  embedInvX_injective (by simp [WeylA2InvXParam.comm_P_Q])
lemma comm_Z_X : (Z : WeylA2Param R ħ) * X = X * Z :=
  embedInvX_injective (by simp [WeylA2InvXParam.comm_Z_X])

lemma single_eq_gen_prod (m : PolyMonom4) (r : R) :
    single (ħ := ħ) m r = algebraMap R _ r * X ^ m.ax * Q ^ m.bq * P ^ m.cp * Z ^ m.dz := by
  apply embedInvX_injective
  simp only [map_mul, map_pow, AlgHom.commutes, embedInvX_single, embedInvX_X, embedInvX_Q,
             embedInvX_P, embedInvX_Z]
  exact WeylA2InvXParam.single_eq_gen_prod (ħ := ħ) m.toMonom4 r

/-- Universal property of `WeylA2Param R ħ = A₂(R; ħ)`: any four elements `(X', Q', P', Z')`
    satisfying the six Weyl relations induce a unique `R`-algebra homomorphism. -/
noncomputable def liftWeylA2Param {A : Type*} [Ring A] [Algebra R A]
    (X' Q' P' Z' : A) (hrel : WeylA2InvXParam.WeylRelationsParam ħ X' Q' P' Z') :
    WeylA2Param R ħ →ₐ[R] A := by
  let evalM : PolyMonom4 → A := fun m => X' ^ m.ax * Q' ^ m.bq * P' ^ m.cp * Z' ^ m.dz
  let f : WeylA2Param R ħ → A := fun F =>
    F.toFinsupp.sum fun m r => algebraMap R A r * evalM m
  have hf_zero : f 0 = 0 := by simp [f, Finsupp.sum]
  have hf_add : ∀ F G, f (F + G) = f F + f G := by
    intro F G; simp only [f, toFinsupp_add]
    refine Finsupp.sum_add_index' (fun _ => by simp) (fun m r₁ r₂ => ?_)
    rw [map_add, add_mul]
  have hf_smul : ∀ r F, f (r • F) = algebraMap R A r * f F := by
    intro r F; simp only [f, toFinsupp_smul]
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    unfold Finsupp.sum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only; rw [smul_eq_mul, map_mul, mul_assoc]
  have hf_single : ∀ m r, f (single m r) = algebraMap R A r * evalM m := by
    intro m r; simp [f, Finsupp.sum_single_index]
  have hf_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → WeylA2Param R ħ),
      f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
    intro ι s g; classical
    induction s using Finset.induction_on with
    | empty => simp [hf_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, hf_add, ih]
  have hcomm_pow : ∀ {u v : A} (_ : u * v = v * u) (n : ℕ), u * v ^ n = v ^ n * u := by
    intro u v hc n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc, ← mul_assoc]
  have hcomm_pows : ∀ {u v : A} (_ : u * v = v * u) (m n : ℕ), u ^ m * v ^ n = v ^ n * u ^ m := by
    intro u v hc m n
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hcomm_pow hc n, ← mul_assoc, ih, mul_assoc]
  have heval_mul : ∀ m₁ m₂ : PolyMonom4, f (mulMonom ħ m₁ m₂) = evalM m₁ * evalM m₂ := by
    intro m₁ m₂
    have hreord :
        evalM m₁ * evalM m₂ =
        X' ^ m₁.ax * Q' ^ m₁.bq * (P' ^ m₁.cp * X' ^ m₂.ax) *
          (Z' ^ m₁.dz * Q' ^ m₂.bq) * P' ^ m₂.cp * Z' ^ m₂.dz := by
      simp only [evalM]
      have hZX := hcomm_pows hrel.comm_Z_X m₁.dz m₂.ax
      calc X' ^ m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp * Z' ^ m₁.dz *
            (X' ^ m₂.ax * Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz)
          = X' ^ m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp * (Z' ^ m₁.dz * X' ^ m₂.ax) *
            Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz := by simp only [mul_assoc]
        _ = X' ^ m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp * (X' ^ m₂.ax * Z' ^ m₁.dz) *
            Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz := by rw [hZX]
        _ = _ := by simp only [mul_assoc]
    rw [hreord, WeylA2InvXParam.pow_Z_mul_pow_Q hrel.bracket_P_X,
        WeylA2InvXParam.pow_Z_mul_pow_Q hrel.bracket_Z_Q]
    unfold mulMonom
    rw [hf_sum]
    simp_rw [hf_sum, hf_single]
    conv_rhs =>
      rw [Finset.mul_sum (s := Finset.range (m₁.cp + 1)), Finset.sum_mul, Finset.sum_mul,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs =>
      rw [Finset.mul_sum (s := Finset.range (m₁.dz + 1)), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [evalM, PolyMonom4.shift, pbwCoeff]
    set ck : R := ((Nat.choose m₁.cp k : ℤ) * fallingFact (m₂.ax : ℤ) k : ℤ) * ħ ^ k
    set cl : R := ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l : ℤ) * ħ ^ l
    have hcoeff :
        algebraMap R A ((((Nat.choose m₁.cp k : ℤ) * fallingFact (m₂.ax : ℤ) k *
          ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l) : ℤ) : R) * ħ ^ (k + l)) =
        algebraMap R A ck * algebraMap R A cl := by
      rw [← map_mul]; congr 1; simp only [ck, cl, pow_add]; push_cast; ring
    rw [hcoeff, pow_add, pow_add, pow_add, pow_add]
    have hQ_X := hcomm_pows hrel.comm_X_Q.symm m₁.bq (m₂.ax - k)
    have hP_Q' := hcomm_pows hrel.comm_P_Q (m₁.cp - k) (m₂.bq - l)
    have hZ_P' := hcomm_pows hrel.comm_P_Z.symm (m₁.dz - l) m₂.cp
    symm
    calc X' ^ m₁.ax * Q' ^ m₁.bq *
          (algebraMap R A ck * X' ^ (m₂.ax - k) * P' ^ (m₁.cp - k)) *
          (algebraMap R A cl * Q' ^ (m₂.bq - l) * Z' ^ (m₁.dz - l)) * P' ^ m₂.cp * Z' ^ m₂.dz
        = algebraMap R A ck * algebraMap R A cl *
          (X' ^ m₁.ax * (Q' ^ m₁.bq * X' ^ (m₂.ax - k)) *
            (P' ^ (m₁.cp - k) * Q' ^ (m₂.bq - l)) * (Z' ^ (m₁.dz - l) * P' ^ m₂.cp) * Z' ^ m₂.dz) := by
          have hc1 : ∀ t : A, t * algebraMap R A ck = algebraMap R A ck * t :=
            fun t => (Algebra.commutes _ _).symm
          have hc2 : ∀ t : A, t * algebraMap R A cl = algebraMap R A cl * t :=
            fun t => (Algebra.commutes _ _).symm
          have hpull : ∀ u v : A, u * (algebraMap R A cl * v) = algebraMap R A cl * (u * v) := by
            intro u v; rw [← mul_assoc, hc2 u, mul_assoc]
          simp only [← mul_assoc]
          rw [hc1 (X' ^ m₁.ax * Q' ^ m₁.bq)]
          simp only [mul_assoc, hpull]
      _ = algebraMap R A ck * algebraMap R A cl *
          (X' ^ m₁.ax * (X' ^ (m₂.ax - k) * Q' ^ m₁.bq) *
            (Q' ^ (m₂.bq - l) * P' ^ (m₁.cp - k)) * (P' ^ m₂.cp * Z' ^ (m₁.dz - l)) * Z' ^ m₂.dz) := by
          rw [hQ_X, hP_Q', hZ_P']
      _ = _ := by simp only [mul_assoc]
  exact
    { toFun := f
      map_one' := by simp [one_def, hf_single, evalM, PolyMonom4.one]
      map_zero' := hf_zero
      map_add' := hf_add
      map_mul' := fun F G => by
        conv_lhs => rw [eq_sum_single F, eq_sum_single G]
        conv_rhs => rw [eq_sum_single F, eq_sum_single G]
        unfold Finsupp.sum
        dsimp only
        rw [Finset.sum_mul, hf_sum, hf_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, hf_sum, hf_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        have hsm : single (ħ := ħ) m₁ (F.toFinsupp m₁) * single m₂ (G.toFinsupp m₂) =
            (F.toFinsupp m₁ * G.toFinsupp m₂) • mulMonom ħ m₁ m₂ := by
          apply embedInvX_injective
          rw [map_mul, embedInvX_single, embedInvX_single, WeylA2InvXParam.single_mul_single,
              map_smul]
          exact congrArg ((F.toFinsupp m₁ * G.toFinsupp m₂) • ·)
            (embedInvXFun_mulMonom m₁ m₂).symm
        rw [hsm, hf_smul, heval_mul, hf_single, hf_single, map_mul]
        have hc : evalM m₁ * algebraMap R A (G.toFinsupp m₂) =
            algebraMap R A (G.toFinsupp m₂) * evalM m₁ := (Algebra.commutes _ _).symm
        calc algebraMap R A (F.toFinsupp m₁) * algebraMap R A (G.toFinsupp m₂) *
              (evalM m₁ * evalM m₂)
            = algebraMap R A (F.toFinsupp m₁) * (algebraMap R A (G.toFinsupp m₂) * evalM m₁) *
              evalM m₂ := by simp only [mul_assoc]
          _ = algebraMap R A (F.toFinsupp m₁) * (evalM m₁ * algebraMap R A (G.toFinsupp m₂)) *
              evalM m₂ := by rw [hc]
          _ = _ := by simp only [mul_assoc]
      commutes' := fun r => by
        change f (single PolyMonom4.one r) = algebraMap R A r
        simp [hf_single, evalM, PolyMonom4.one] }

@[simp] lemma liftWeylA2Param_X {A : Type*} [Ring A] [Algebra R A]
    (X' Q' P' Z' : A) (hrel) :
    liftWeylA2Param (ħ := ħ) X' Q' P' Z' hrel X = X' := by
  simp [liftWeylA2Param, X, Finsupp.sum_single_index]

@[simp] lemma liftWeylA2Param_Q {A : Type*} [Ring A] [Algebra R A]
    (X' Q' P' Z' : A) (hrel) :
    liftWeylA2Param (ħ := ħ) X' Q' P' Z' hrel Q = Q' := by
  simp [liftWeylA2Param, Q, Finsupp.sum_single_index]

@[simp] lemma liftWeylA2Param_P {A : Type*} [Ring A] [Algebra R A]
    (X' Q' P' Z' : A) (hrel) :
    liftWeylA2Param (ħ := ħ) X' Q' P' Z' hrel P = P' := by
  simp [liftWeylA2Param, P, Finsupp.sum_single_index]

@[simp] lemma liftWeylA2Param_Z {A : Type*} [Ring A] [Algebra R A]
    (X' Q' P' Z' : A) (hrel) :
    liftWeylA2Param (ħ := ħ) X' Q' P' Z' hrel Z = Z' := by
  simp [liftWeylA2Param, Z, Finsupp.sum_single_index]

/-- Two `R`-algebra homomorphisms from `WeylA2Param R ħ` agreeing on `X, Q, P, Z` are equal. -/
theorem algHom_ext_gens {A : Type*} [Ring A] [Algebra R A]
    (f g : WeylA2Param R ħ →ₐ[R] A)
    (hX : f X = g X) (hQ : f Q = g Q) (hP : f P = g P) (hZ : f Z = g Z) : f = g := by
  ext F
  conv_lhs => rw [eq_sum_single F]
  conv_rhs => rw [eq_sum_single F]
  unfold Finsupp.sum
  dsimp only
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [single_eq_gen_prod]
  simp only [map_mul, map_pow, AlgHom.commutes, hX, hQ, hP, hZ]

end GeneratorsAndLift

section SimplicityAndInjectivity

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma bracket_single_X (m : PolyMonom4) (r : K) :
    single (ħ := (1 : K)) m r * X - X * single m r =
    if m.cp = 0 then 0 else single ⟨m.ax, m.bq, m.cp - 1, m.dz⟩ ((m.cp : K) * r) := by
  apply embedInvX_injective
  simp only [map_sub, map_mul, embedInvX_X, embedInvX_single]
  rw [WeylA2InvXParam.X_mul_single]
  have hL : WeylA2InvXParam.single (ħ := (1 : K)) m.toMonom4 r * WeylA2InvXParam.X =
      WeylA2InvXParam.single ⟨(m.ax : ℤ) + 1, m.bq, m.cp, m.dz⟩ r +
      if m.cp = 0 then 0
      else WeylA2InvXParam.single ⟨(m.ax : ℤ), m.bq, m.cp - 1, m.dz⟩ ((m.cp : K) * r) := by
    rw [WeylA2InvXParam.X, WeylA2InvXParam.single_mul_single, mul_one]
    unfold WeylA2InvXParam.mulMonom
    have hinner : ∀ k ∈ Finset.range (m.toMonom4.cp + 1),
        ∑ l ∈ Finset.range (m.toMonom4.dz + 1),
          WeylA2InvXParam.single (ħ := (1 : K)) (Monom4.shift m.toMonom4 ⟨1, 0, 0, 0⟩ k l)
            ((WeylA2InvXParam.pbwCoeff m.toMonom4 ⟨1, 0, 0, 0⟩ k l : K) * (1 : K) ^ (k + l)) =
        WeylA2InvXParam.single (Monom4.shift m.toMonom4 ⟨1, 0, 0, 0⟩ k 0)
          ((Nat.choose m.cp k : K) * (fallingFact 1 k : K)) := by
      intro k _
      rw [Finset.sum_eq_single 0]
      · unfold WeylA2InvXParam.pbwCoeff PolyMonom4.toMonom4; simp
      · intro l _ hl
        unfold WeylA2InvXParam.pbwCoeff
        simp [fallingFact_zero_base l (Nat.pos_of_ne_zero hl)]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    rw [Finset.sum_congr rfl hinner]
    change r • ∑ k ∈ Finset.range (m.cp + 1), _ = _
    cases hcp : m.cp with
    | zero =>
      simp [Monom4.shift, PolyMonom4.toMonom4, hcp, fallingFact, WeylA2InvXParam.smul_single]
    | succ c =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∀ k ∈ Finset.range c,
          WeylA2InvXParam.single (ħ := (1 : K))
            (Monom4.shift m.toMonom4 ⟨1, 0, 0, 0⟩ (k + 1 + 1) 0)
            ((Nat.choose (c + 1) (k + 1 + 1) : K) * (fallingFact 1 (k + 1 + 1) : K)) = 0 := by
        intro k _
        have hf0 : fallingFact (1 : ℤ) (k + 1 + 1) = 0 :=
          fallingFact_nat_eq_zero_of_lt 1 (k + 1 + 1) (by omega)
        simp [hf0]
      rw [Finset.sum_eq_zero hrest, zero_add]
      simp only [Nat.choose_zero_right, fallingFact, Nat.cast_one,
                 Int.cast_one, mul_one, Monom4.shift, PolyMonom4.toMonom4, hcp,
                 Nat.sub_zero, Nat.add_zero, Nat.add_sub_cancel,
                 smul_add, WeylA2InvXParam.smul_single]
      rw [add_comm]
      congr 1
      congr 1
      · simp
      · rw [Nat.zero_add, Nat.choose_one_right]
        simp [mul_comm]
  rw [hL]
  split_ifs with h0
  · simp [PolyMonom4.toMonom4]
  · simp [PolyMonom4.toMonom4]

omit [CharZero K] in
lemma bracket_single_Q (m : PolyMonom4) (r : K) :
    single (ħ := (1 : K)) m r * Q - Q * single m r =
    if m.dz = 0 then 0 else single ⟨m.ax, m.bq, m.cp, m.dz - 1⟩ ((m.dz : K) * r) := by
  apply embedInvX_injective
  simp only [map_sub, map_mul, embedInvX_Q, embedInvX_single]
  rw [WeylA2InvXParam.Q_mul_single]
  have hL : WeylA2InvXParam.single (ħ := (1 : K)) m.toMonom4 r * WeylA2InvXParam.Q =
      WeylA2InvXParam.single ⟨(m.ax : ℤ), m.bq + 1, m.cp, m.dz⟩ r +
      if m.dz = 0 then 0
      else WeylA2InvXParam.single ⟨(m.ax : ℤ), m.bq, m.cp, m.dz - 1⟩ ((m.dz : K) * r) := by
    rw [WeylA2InvXParam.Q, WeylA2InvXParam.single_mul_single, mul_one]
    unfold WeylA2InvXParam.mulMonom
    rw [Finset.sum_eq_single 0]
    · change r • ∑ l ∈ Finset.range (m.dz + 1), _ = _
      cases hdz : m.dz with
      | zero =>
        simp [Monom4.shift, WeylA2InvXParam.pbwCoeff, PolyMonom4.toMonom4, hdz, fallingFact,
              WeylA2InvXParam.smul_single]
      | succ d =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∀ l ∈ Finset.range d,
            WeylA2InvXParam.single (ħ := (1 : K))
              (Monom4.shift m.toMonom4 ⟨0, 1, 0, 0⟩ 0 (l + 1 + 1))
              ((WeylA2InvXParam.pbwCoeff m.toMonom4 ⟨0, 1, 0, 0⟩ 0 (l + 1 + 1) : K) *
                (1 : K) ^ (0 + (l + 1 + 1))) = 0 := by
          intro l _
          have hf0 : fallingFact (1 : ℤ) (l + 1 + 1) = 0 :=
            fallingFact_nat_eq_zero_of_lt 1 (l + 1 + 1) (by omega)
          simp [WeylA2InvXParam.pbwCoeff, hf0]
        rw [Finset.sum_eq_zero hrest, zero_add]
        simp only [WeylA2InvXParam.pbwCoeff, Monom4.shift, PolyMonom4.toMonom4, hdz,
                   Nat.choose_zero_right, fallingFact, Nat.cast_one,
                   Int.cast_one, mul_one, one_mul, one_pow, Nat.sub_zero,
                   Nat.sub_self, Nat.add_sub_cancel, add_zero,
                   smul_add, WeylA2InvXParam.smul_single, add_comm]
        simp [mul_comm]
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      unfold WeylA2InvXParam.pbwCoeff
      simp [fallingFact_zero_base k (Nat.pos_of_ne_zero hk)]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  rw [hL]
  split_ifs with h0
  · simp [PolyMonom4.toMonom4]
  · simp [PolyMonom4.toMonom4]

omit [CharZero K] in
lemma bracket_P_single (m : PolyMonom4) (r : K) :
    (P : WeylA2 K) * single m r - single m r * P =
    if m.ax = 0 then 0 else single ⟨m.ax - 1, m.bq, m.cp, m.dz⟩ ((m.ax : K) * r) := by
  apply embedInvX_injective
  simp only [map_sub, map_mul, embedInvX_P, embedInvX_single]
  rw [WeylA2InvXParam.single_mul_P, WeylA2InvXParam.P, WeylA2InvXParam.single_mul_single, one_mul]
  unfold WeylA2InvXParam.mulMonom
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
             WeylA2InvXParam.pbwCoeff, Monom4.shift, PolyMonom4.toMonom4, fallingFact,
             Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one, Int.cast_one,
             mul_one, one_mul, one_pow, Nat.sub_zero, Nat.sub_self, sub_zero,
             smul_add, WeylA2InvXParam.smul_single, Nat.add_comm 1 m.cp]
  split_ifs with hax
  · simp only [hax, Nat.cast_zero, Int.cast_zero, mul_zero, WeylA2InvXParam.single_zero,
               add_zero, sub_self, map_zero]
  · have hsub : ((m.ax - 1 : ℕ) : ℤ) = (m.ax : ℤ) - 1 := Nat.cast_sub (Nat.pos_of_ne_zero hax)
    simp only [hsub, Int.cast_natCast, embedInvX_single, PolyMonom4.toMonom4]
    rw [mul_comm r (m.ax : K)]
    abel

omit [CharZero K] in
lemma bracket_Z_single (m : PolyMonom4) (r : K) :
    (Z : WeylA2 K) * single m r - single m r * Z =
    if m.bq = 0 then 0 else single ⟨m.ax, m.bq - 1, m.cp, m.dz⟩ ((m.bq : K) * r) := by
  apply embedInvX_injective
  simp only [map_sub, map_mul, embedInvX_Z, embedInvX_single]
  rw [WeylA2InvXParam.single_mul_Z, WeylA2InvXParam.Z, WeylA2InvXParam.single_mul_single, one_mul]
  unfold WeylA2InvXParam.mulMonom
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
             WeylA2InvXParam.pbwCoeff, Monom4.shift, PolyMonom4.toMonom4, fallingFact,
             Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one, Int.cast_one,
             mul_one, one_mul, one_pow, Nat.sub_zero, Nat.sub_self, sub_zero,
             smul_add, WeylA2InvXParam.smul_single, Nat.add_comm 1 m.dz]
  split_ifs with hbq
  · simp only [hbq, Nat.cast_zero, Int.cast_zero, mul_zero, WeylA2InvXParam.single_zero,
               add_zero, sub_self, map_zero]
  · simp only [Int.cast_natCast, embedInvX_single, PolyMonom4.toMonom4]
    rw [mul_comm r (m.bq : K)]
    abel

def diffP (A : WeylA2 K) : WeylA2 K :=
  A.toFinsupp.sum fun m r =>
    if m.cp = 0 then 0 else single ⟨m.ax, m.bq, m.cp - 1, m.dz⟩ ((m.cp : K) * r)

def diffZ (A : WeylA2 K) : WeylA2 K :=
  A.toFinsupp.sum fun m r =>
    if m.dz = 0 then 0 else single ⟨m.ax, m.bq, m.cp, m.dz - 1⟩ ((m.dz : K) * r)

def diffX (A : WeylA2 K) : WeylA2 K :=
  A.toFinsupp.sum fun m r =>
    if m.ax = 0 then 0 else single ⟨m.ax - 1, m.bq, m.cp, m.dz⟩ ((m.ax : K) * r)

def diffQ (A : WeylA2 K) : WeylA2 K :=
  A.toFinsupp.sum fun m r =>
    if m.bq = 0 then 0 else single ⟨m.ax, m.bq - 1, m.cp, m.dz⟩ ((m.bq : K) * r)

omit [CharZero K] in
lemma diffP_eq_bracket (A : WeylA2 K) : diffP A = A * X - X * A := by
  conv_rhs => rw [eq_sum_single A]
  unfold diffP Finsupp.sum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => (bracket_single_X m _).symm

omit [CharZero K] in
lemma diffZ_eq_bracket (A : WeylA2 K) : diffZ A = A * Q - Q * A := by
  conv_rhs => rw [eq_sum_single A]
  unfold diffZ Finsupp.sum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => (bracket_single_Q m _).symm

omit [CharZero K] in
lemma diffX_eq_bracket (A : WeylA2 K) : diffX A = P * A - A * P := by
  conv_rhs => rw [eq_sum_single A]
  unfold diffX Finsupp.sum
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => (bracket_P_single m _).symm

omit [CharZero K] in
lemma diffQ_eq_bracket (A : WeylA2 K) : diffQ A = Z * A - A * Z := by
  conv_rhs => rw [eq_sum_single A]
  unfold diffQ Finsupp.sum
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => (bracket_Z_single m _).symm

omit [CharZero K] in
private lemma mem_support_sum_poly {ι : Type*} (s : Finset ι) (f : ι → WeylA2 K)
    {u : PolyMonom4} (hu : u ∈ (∑ i ∈ s, f i).toFinsupp.support) :
    ∃ i ∈ s, u ∈ (f i).toFinsupp.support := by
  by_contra hall
  push Not at hall
  have hzero : (∑ i ∈ s, f i).toFinsupp u = 0 := by
    rw [toFinsupp_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (hall i hi)
  exact Finsupp.mem_support_iff.mp hu hzero

/-- **Simplicity / Automatic Injectivity Theorem for Canonical `A₂(K)`:**
    Over any field `K` of characteristic `0`, EVERY `K`-algebra homomorphism
    `φ : WeylA2 K →ₐ[K] B` into any nontrivial `K`-algebra `B` is **injective**! -/
theorem weylA2_hom_injective {B : Type*} [Ring B] [Nontrivial B] [Algebra K B]
    (φ : WeylA2 K →ₐ[K] B) : Function.Injective φ := by
  have hker : ∀ N : ℕ, ∀ A : WeylA2 K,
      (∀ m ∈ A.toFinsupp.support, m.totalDeg ≤ N) → φ A = 0 → A = 0 := by
    intro N
    induction N with
    | zero =>
      intro A hdeg hφA
      have hA_eq : A = algebraMap K (WeylA2 K) (A.coeff PolyMonom4.one) := by
        ext m
        by_cases hm : m = PolyMonom4.one
        · subst hm
          change A.toFinsupp PolyMonom4.one = (Finsupp.single PolyMonom4.one (A.coeff PolyMonom4.one)) PolyMonom4.one
          simp [coeff]
        · have hnot : m ∉ A.toFinsupp.support := by
            intro hmem
            have hd0 := Nat.le_zero.mp (hdeg m hmem)
            unfold PolyMonom4.totalDeg at hd0
            exact hm (PolyMonom4.ext (by change m.ax = 0; omega) (by change m.bq = 0; omega)
              (by change m.cp = 0; omega) (by change m.dz = 0; omega))
          have h0 : A.toFinsupp m = 0 := Finsupp.notMem_support_iff.mp hnot
          change A.toFinsupp m = (Finsupp.single PolyMonom4.one (A.coeff PolyMonom4.one)) m
          rw [h0, Finsupp.single_eq_of_ne hm]
      rw [hA_eq, AlgHom.commutes] at hφA
      have hc0 : A.coeff PolyMonom4.one = 0 := by
        by_contra hne
        have h1 : (1 : B) = 0 := by
          calc (1 : B) = algebraMap K B ((A.coeff PolyMonom4.one)⁻¹ * A.coeff PolyMonom4.one) := by
                rw [inv_mul_cancel₀ hne, map_one]
            _ = algebraMap K B (A.coeff PolyMonom4.one)⁻¹ * algebraMap K B (A.coeff PolyMonom4.one) :=
                map_mul _ _ _
            _ = 0 := by rw [hφA, mul_zero]
        exact one_ne_zero h1
      rw [hA_eq, hc0, map_zero]
    | succ N ih =>
      intro A hdeg hφA
      have hdP0 : diffP A = 0 := by
        apply ih (diffP A)
        · intro u hu
          obtain ⟨m, hm, hum⟩ := mem_support_sum_poly _ _ hu
          dsimp only at hum
          split_ifs at hum with h0
          · simp at hum
          · rw [toFinsupp_single, Finsupp.mem_support_iff] at hum
            have hu_eq : u = ⟨m.ax, m.bq, m.cp - 1, m.dz⟩ := by
              by_contra hne; exact hum (Finsupp.single_eq_of_ne hne)
            have := hdeg m hm; rw [hu_eq]; unfold PolyMonom4.totalDeg at this ⊢; dsimp only; omega
        · rw [diffP_eq_bracket, map_sub, map_mul, map_mul, hφA, zero_mul, mul_zero, sub_self]
      have hdZ0 : diffZ A = 0 := by
        apply ih (diffZ A)
        · intro u hu
          obtain ⟨m, hm, hum⟩ := mem_support_sum_poly _ _ hu
          dsimp only at hum
          split_ifs at hum with h0
          · simp at hum
          · rw [toFinsupp_single, Finsupp.mem_support_iff] at hum
            have hu_eq : u = ⟨m.ax, m.bq, m.cp, m.dz - 1⟩ := by
              by_contra hne; exact hum (Finsupp.single_eq_of_ne hne)
            have := hdeg m hm; rw [hu_eq]; unfold PolyMonom4.totalDeg at this ⊢; dsimp only; omega
        · rw [diffZ_eq_bracket, map_sub, map_mul, map_mul, hφA, zero_mul, mul_zero, sub_self]
      have hdX0 : diffX A = 0 := by
        apply ih (diffX A)
        · intro u hu
          obtain ⟨m, hm, hum⟩ := mem_support_sum_poly _ _ hu
          dsimp only at hum
          split_ifs at hum with h0
          · simp at hum
          · rw [toFinsupp_single, Finsupp.mem_support_iff] at hum
            have hu_eq : u = ⟨m.ax - 1, m.bq, m.cp, m.dz⟩ := by
              by_contra hne; exact hum (Finsupp.single_eq_of_ne hne)
            have := hdeg m hm; rw [hu_eq]; unfold PolyMonom4.totalDeg at this ⊢; dsimp only; omega
        · rw [diffX_eq_bracket, map_sub, map_mul, map_mul, hφA, zero_mul, mul_zero, sub_self]
      have hdQ0 : diffQ A = 0 := by
        apply ih (diffQ A)
        · intro u hu
          obtain ⟨m, hm, hum⟩ := mem_support_sum_poly _ _ hu
          dsimp only at hum
          split_ifs at hum with h0
          · simp at hum
          · rw [toFinsupp_single, Finsupp.mem_support_iff] at hum
            have hu_eq : u = ⟨m.ax, m.bq - 1, m.cp, m.dz⟩ := by
              by_contra hne; exact hum (Finsupp.single_eq_of_ne hne)
            have := hdeg m hm; rw [hu_eq]; unfold PolyMonom4.totalDeg at this ⊢; dsimp only; omega
        · rw [diffQ_eq_bracket, map_sub, map_mul, map_mul, hφA, zero_mul, mul_zero, sub_self]
      apply ih A _ hφA
      intro m hm
      have hcp0 : m.cp = 0 := by
        by_contra hne
        have hzero : (diffP A).coeff ⟨m.ax, m.bq, m.cp - 1, m.dz⟩ = 0 := by rw [hdP0, coeff_zero]
        unfold diffP Finsupp.sum at hzero
        rw [coeff_sum, Finset.sum_eq_single m] at hzero
        · dsimp only at hzero
          rw [ite_eq_right hne, coeff_single_self] at hzero
          exact Finsupp.mem_support_iff.mp hm ((mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hne))
        · intro x _ hxm; dsimp only; split_ifs with hx0
          · simp
          · rw [coeff_single, ite_eq_right]
            intro heq; apply hxm; simp only [PolyMonom4.mk.injEq] at heq
            exact PolyMonom4.ext heq.1 heq.2.1 (by omega) heq.2.2.2
        · intro hnot; exact absurd hm hnot
      have hdz0 : m.dz = 0 := by
        by_contra hne
        have hzero : (diffZ A).coeff ⟨m.ax, m.bq, m.cp, m.dz - 1⟩ = 0 := by rw [hdZ0, coeff_zero]
        unfold diffZ Finsupp.sum at hzero
        rw [coeff_sum, Finset.sum_eq_single m] at hzero
        · dsimp only at hzero
          rw [ite_eq_right hne, coeff_single_self] at hzero
          exact Finsupp.mem_support_iff.mp hm ((mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hne))
        · intro x _ hxm; dsimp only; split_ifs with hx0
          · simp
          · rw [coeff_single, ite_eq_right]
            intro heq; apply hxm; simp only [PolyMonom4.mk.injEq] at heq
            exact PolyMonom4.ext heq.1 heq.2.1 heq.2.2.1 (by omega)
        · intro hnot; exact absurd hm hnot
      have hax0 : m.ax = 0 := by
        by_contra hne
        have hzero : (diffX A).coeff ⟨m.ax - 1, m.bq, m.cp, m.dz⟩ = 0 := by rw [hdX0, coeff_zero]
        unfold diffX Finsupp.sum at hzero
        rw [coeff_sum, Finset.sum_eq_single m] at hzero
        · dsimp only at hzero
          rw [ite_eq_right hne, coeff_single_self] at hzero
          exact Finsupp.mem_support_iff.mp hm ((mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hne))
        · intro x _ hxm; dsimp only; split_ifs with hx0
          · simp
          · rw [coeff_single, ite_eq_right]
            intro heq; apply hxm; simp only [PolyMonom4.mk.injEq] at heq
            exact PolyMonom4.ext (by omega) heq.2.1 heq.2.2.1 heq.2.2.2
        · intro hnot; exact absurd hm hnot
      have hbq0 : m.bq = 0 := by
        by_contra hne
        have hzero : (diffQ A).coeff ⟨m.ax, m.bq - 1, m.cp, m.dz⟩ = 0 := by rw [hdQ0, coeff_zero]
        unfold diffQ Finsupp.sum at hzero
        rw [coeff_sum, Finset.sum_eq_single m] at hzero
        · dsimp only at hzero
          rw [ite_eq_right hne, coeff_single_self] at hzero
          exact Finsupp.mem_support_iff.mp hm ((mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hne))
        · intro x _ hxm; dsimp only; split_ifs with hx0
          · simp
          · rw [coeff_single, ite_eq_right]
            intro heq; apply hxm; simp only [PolyMonom4.mk.injEq] at heq
            exact PolyMonom4.ext heq.1 (by omega) heq.2.2.1 heq.2.2.2
        · intro hnot; exact absurd hm hnot
      unfold PolyMonom4.totalDeg; simp [hax0, hbq0, hcp0, hdz0]
  intro A B hAB
  have hsub : φ (A - B) = 0 := by rw [map_sub, hAB, sub_self]
  exact sub_eq_zero.mp (hker ((A - B).toFinsupp.support.sup PolyMonom4.totalDeg) (A - B)
    (fun m hm => Finset.le_sup (f := PolyMonom4.totalDeg) hm) hsub)

instance instNontrivial : Nontrivial (WeylA2 K) :=
  ⟨⟨1, 0, fun h => by
    have h1 := congrArg (fun A => A.coeff PolyMonom4.one) h
    simp [one_def] at h1⟩⟩

end SimplicityAndInjectivity

end

end WeylA2Param

/-! ### Section 4: Canonical `DC₂(K)` Statement & Non-Surjectivity / Skew-Field Core -/

/-- **Canonical Statement of the Second Weyl Algebra Dixmier Conjecture `DC₂(K)`:**
    Every unital `K`-algebra endomorphism of the canonical second Weyl algebra `A₂(K)`
    is surjective (equivalently, an automorphism, since `A₂(K)` is simple in char 0). -/
def DixmierConjecture2 (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ φ : WeylA2 K →ₐ[K] WeylA2 K, Function.Surjective φ

/-- Non-surjectivity criterion via a localized involution `τ` on `A₂(K)[x⁻¹]`. -/
theorem not_surjective_of_localized_involution
    {K : Type*} [Field K] [CharZero K]
    (φ : WeylA2 K →ₐ[K] WeylA2 K)
    (τ : WeylA2InvX K →ₐ[K] WeylA2InvX K)
    (hX : τ (WeylA2Param.embedInvX (φ WeylA2Param.X)) = WeylA2Param.embedInvX (φ WeylA2Param.X))
    (hQ : τ (WeylA2Param.embedInvX (φ WeylA2Param.Q)) = WeylA2Param.embedInvX (φ WeylA2Param.Q))
    (hP : τ (WeylA2Param.embedInvX (φ WeylA2Param.P)) = WeylA2Param.embedInvX (φ WeylA2Param.P))
    (hZ : τ (WeylA2Param.embedInvX (φ WeylA2Param.Z)) = WeylA2Param.embedInvX (φ WeylA2Param.Z))
    (hflip : τ WeylA2InvXParam.X = -WeylA2InvXParam.X) :
    (∀ a : WeylA2 K, φ a ≠ WeylA2Param.X) ∧ ¬ Function.Surjective φ := by
  have hcomp : τ.comp (WeylA2Param.embedInvX.comp φ) = WeylA2Param.embedInvX.comp φ :=
    WeylA2Param.algHom_ext_gens _ _ hX hQ hP hZ
  have hnot : ∀ a : WeylA2 K, φ a ≠ WeylA2Param.X := by
    intro a ha
    have hfix : τ WeylA2InvXParam.X = WeylA2InvXParam.X := by
      have := congrArg (fun f => f a) hcomp
      simpa [AlgHom.comp_apply, ha, WeylA2Param.embedInvX_X] using this
    have h2 : (WeylA2InvXParam.X : WeylA2InvX K) + WeylA2InvXParam.X = 0 := by
      calc (WeylA2InvXParam.X : WeylA2InvX K) + WeylA2InvXParam.X
          = WeylA2InvXParam.X + (-WeylA2InvXParam.X) := by rw [← hflip, hfix]
        _ = 0 := add_neg_cancel _
    have hc := congrArg (fun u => u.coeff ⟨1, 0, 0, 0⟩) h2
    simp only [WeylA2InvXParam.coeff_add, WeylA2InvXParam.coeff_zero, WeylA2InvXParam.X,
               WeylA2InvXParam.coeff_single_self] at hc
    have htwo : (2 : K) ≠ 0 := by norm_num
    have h2eq : (2 : K) = 1 + 1 := by norm_num
    exact htwo (h2eq.trans hc)
  refine ⟨hnot, fun hsurj => ?_⟩
  rcases hsurj WeylA2Param.X with ⟨a, ha⟩
  exact hnot a ha

/-- **Skew-Field / Division-Ring Non-Birationality Theorem:**
    In ANY division ring `D` (`Frac(A₂(K))`) over `K` into which `A₂(K)[x⁻¹]` embeds via `j` with
    `j X ≠ 0` and on which `τ` extends to a `K`-algebra homomorphism `τD : D →ₐ[K] D` with
    `τD (j X) = -j X`, the fixed-point locus `RingHom.eqLocus τD.toRingHom (RingHom.id D)` is a
    division subring (closed under multiplicative inverses `⁻¹`), contains `j (embedInvX (range φ))`,
    and strictly excludes `j X`. -/
theorem skewField_not_surjective_of_involution
    {K : Type*} [Field K] [CharZero K]
    {D : Type*} [DivisionRing D] [Algebra K D]
    (φ : WeylA2 K →ₐ[K] WeylA2 K)
    (j : WeylA2InvX K →ₐ[K] D)
    (τD : D →ₐ[K] D)
    (hjX : j WeylA2InvXParam.X ≠ 0)
    (hflipD : τD (j WeylA2InvXParam.X) = -(j WeylA2InvXParam.X))
    (hfix_gens :
      τD (j (WeylA2Param.embedInvX (φ WeylA2Param.X))) = j (WeylA2Param.embedInvX (φ WeylA2Param.X)) ∧
      τD (j (WeylA2Param.embedInvX (φ WeylA2Param.Q))) = j (WeylA2Param.embedInvX (φ WeylA2Param.Q)) ∧
      τD (j (WeylA2Param.embedInvX (φ WeylA2Param.P))) = j (WeylA2Param.embedInvX (φ WeylA2Param.P)) ∧
      τD (j (WeylA2Param.embedInvX (φ WeylA2Param.Z))) = j (WeylA2Param.embedInvX (φ WeylA2Param.Z))) :
    (∀ u ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D),
      u⁻¹ ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    (∀ a : WeylA2 K,
      j (WeylA2Param.embedInvX (φ a)) ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    j WeylA2InvXParam.X ∉ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
  have hinv : ∀ u ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D),
      u⁻¹ ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
    intro u hu
    change τD u⁻¹ = u⁻¹
    change τD u = u at hu
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have h1 : u * τD u⁻¹ = 1 := by
        calc u * τD u⁻¹ = τD u * τD u⁻¹ := by rw [hu]
          _ = τD (u * u⁻¹) := (map_mul _ _ _).symm
          _ = 1 := by rw [mul_inv_cancel₀ hu0, map_one]
      calc τD u⁻¹ = 1 * τD u⁻¹ := (one_mul _).symm
        _ = (u⁻¹ * u) * τD u⁻¹ := by rw [inv_mul_cancel₀ hu0]
        _ = u⁻¹ * (u * τD u⁻¹) := mul_assoc _ _ _
        _ = u⁻¹ := by rw [h1, mul_one]
  have hcomp : τD.comp (j.comp (WeylA2Param.embedInvX.comp φ)) =
      j.comp (WeylA2Param.embedInvX.comp φ) :=
    WeylA2Param.algHom_ext_gens _ _ hfix_gens.1 hfix_gens.2.1 hfix_gens.2.2.1 hfix_gens.2.2.2
  have him : ∀ a : WeylA2 K,
      j (WeylA2Param.embedInvX (φ a)) ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
    intro a
    change τD (j (WeylA2Param.embedInvX (φ a))) = j (WeylA2Param.embedInvX (φ a))
    exact congrArg (fun f => f a) hcomp
  have hnot : j WeylA2InvXParam.X ∉ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
    intro hfix
    change τD (j WeylA2InvXParam.X) = j WeylA2InvXParam.X at hfix
    have h2 : j WeylA2InvXParam.X + j WeylA2InvXParam.X = 0 := by
      calc j WeylA2InvXParam.X + j WeylA2InvXParam.X
          = j WeylA2InvXParam.X + -(j WeylA2InvXParam.X) := by rw [← hflipD, hfix]
        _ = 0 := add_neg_cancel _
    have htwo : (2 : D) * j WeylA2InvXParam.X = 0 := by
      rw [two_mul]; exact h2
    have htwo_ne : (2 : D) ≠ 0 := by
      have h2alg : (2 : D) = algebraMap K D 2 := (map_ofNat (algebraMap K D) 2).symm
      rw [h2alg]
      intro h0
      have h2K : (2 : K) ≠ 0 := by norm_num
      have h1 : (1 : D) = 0 := by
        calc (1 : D) = algebraMap K D ((2 : K)⁻¹ * 2) := by rw [inv_mul_cancel₀ h2K, map_one]
          _ = algebraMap K D (2 : K)⁻¹ * algebraMap K D 2 := map_mul _ _ _
          _ = 0 := by rw [h0, mul_zero]
      exact one_ne_zero h1
    exact hjX ((mul_eq_zero.mp htwo).resolve_left htwo_ne)
  exact ⟨hinv, him, hnot⟩

/-! ### Section 5: Kronecker Ring-Homomorphism Verification Engine (ZERO `native_decide`) -/

/-- Structurally recursive integer exponentiation (kernel-reducible by `rfl` without threshold warnings). -/
def intPowNat (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => b * intPowNat b n

lemma intPowNat_eq_pow (b : ℤ) : ∀ n : ℕ, intPowNat b n = b ^ n
  | 0 => (pow_zero b).symm
  | n + 1 => by rw [intPowNat, intPowNat_eq_pow b n, pow_succ']

/-- 1-variable Kronecker uniqueness: if `f ∈ ℤ[T]` has `2 * |f.coeff i| < B` (`B > 0`)
    and `f.eval B = 0`, then `f = 0`. -/
theorem poly_eq_zero_of_eval_eq_zero (f : Polynomial ℤ) (B : ℤ) (hB : 0 < B)
    (hcoeff : ∀ i, 2 * |f.coeff i| < B) (heval : f.eval B = 0) : f = 0 := by
  have haux : ∀ n : ℕ, ∀ p : Polynomial ℤ, p.natDegree ≤ n →
      (∀ i, 2 * |p.coeff i| < B) → p.eval B = 0 → p = 0 := by
    intro n
    induction n with
    | zero =>
      intro p hdeg _ hev
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hev ⊢
      simp only [Polynomial.eval_C] at hev
      rw [hev, map_zero]
    | succ n ih =>
      intro p hdeg hc hev
      let c0 : ℤ := p.coeff 0
      let g : Polynomial ℤ := p.divX
      have hp_eq : p = Polynomial.C c0 + Polynomial.X * g := by
        simpa [c0, g, add_comm, mul_comm] using (Polynomial.X_mul_divX_add p).symm
      have hev' : c0 + B * g.eval B = 0 := by
        have := hev; rw [hp_eq] at this
        simpa [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] using this
      have hdvd : B ∣ c0 := ⟨-g.eval B, by linarith⟩
      have hc0_zero : c0 = 0 := by
        rcases hdvd with ⟨k, hk⟩
        have hlt : 2 * |B * k| < B := by rw [← hk]; exact hc 0
        rw [abs_mul, abs_of_pos hB] at hlt
        have hk0 : |k| = 0 := by have := abs_nonneg k; nlinarith
        have : k = 0 := abs_eq_zero.mp hk0
        rw [hk, this, mul_zero]
      have hgev : g.eval B = 0 := by
        rw [hc0_zero, zero_add] at hev'
        exact (mul_eq_zero.mp hev').resolve_left (ne_of_gt hB)
      have hg_deg : g.natDegree ≤ n := by
        by_cases hg0 : g = 0
        · simp [hg0]
        · have hp_eq' : p = Polynomial.X * g := by rw [hp_eq, hc0_zero, map_zero, zero_add]
          have hnd : p.natDegree = g.natDegree + 1 := by
            rw [hp_eq', Polynomial.natDegree_X_mul hg0]
          omega
      have hg_c : ∀ i, 2 * |g.coeff i| < B := by
        intro i; rw [Polynomial.coeff_divX]; exact hc (i + 1)
      have hg0 : g = 0 := ih g hg_deg hg_c hgev
      rw [hp_eq, hc0_zero, hg0]; simp
  exact haux f.natDegree f le_rfl hcoeff heval

/-- Geometric sum upper bound: for `M ≥ 1` and `D : ℕ`,
    `2 * ∑ j ∈ Finset.range (D + 1), (M - 1) * (2 * M)^j < (2 * M)^(D + 1)`. -/
lemma geom_sum_kronecker_bound (M : ℕ) (hM : 0 < M) :
    ∀ D : ℕ, 2 * (∑ j ∈ Finset.range (D + 1), ((M : ℤ) - 1) * (2 * (M : ℤ)) ^ j) <
      (2 * (M : ℤ)) ^ (D + 1)
  | 0 => by simp
  | D + 1 => by
      rw [Finset.sum_range_succ, mul_add]
      have ih := geom_sum_kronecker_bound M hM D
      have hpow : (2 * (M : ℤ)) ^ (D + 1 + 1) = (2 * (M : ℤ)) * (2 * (M : ℤ)) ^ (D + 1) := by
        rw [pow_succ']
      rw [hpow]
      have hpos : (0 : ℤ) < (2 * (M : ℤ)) ^ (D + 1) := pow_pos (by omega) _
      nlinarith

/-- **2-Variable Kronecker Uniqueness Theorem (ZERO `native_decide`, pure Mathlib):**
    If `P ∈ ℤ[x, q]` has `deg_q P ≤ Dq`, every coefficient satisfies `|P.coeff m| < M` (`M > 0`),
    and `P((2M)^(Dq + 1), 2M) = 0`, then `P = 0`. -/
theorem mvPoly2_eq_zero_of_eval_eq_zero
    (P : MvPolynomial (Fin 2) ℤ) (Dq M : ℕ) (hM : 0 < M)
    (hdeg_q : ∀ m ∈ P.support, m 1 ≤ Dq)
    (hcoeff : ∀ m, |P.coeff m| < (M : ℤ))
    (heval : MvPolynomial.eval ![((2 * (M : ℤ)) ^ (Dq + 1)), (2 * (M : ℤ))] P = 0) :
    P = 0 := by
  let Bq : ℤ := 2 * (M : ℤ)
  let Bx : ℤ := Bq ^ (Dq + 1)
  have hBq : 0 < Bq := by dsimp [Bq]; omega
  have hBx : 0 < Bx := pow_pos hBq _
  -- Specialize q ↦ Bq to get a univariate polynomial Q ∈ ℤ[x]
  let evalQ : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C Bq]
  let Q : Polynomial ℤ := evalQ P
  have hQ_eval : Q.eval Bx = 0 := by
    have hcomp : (Polynomial.evalRingHom Bx).comp evalQ = MvPolynomial.eval ![Bx, Bq] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evalQ]
      · intro i; fin_cases i <;> simp [evalQ]
    have := congrArg (fun f => f P) hcomp
    simpa [Q, Bx, Bq, heval] using this
  -- For each x-degree i, define the q-slice polynomial p_i ∈ ℤ[q]
  let slice (i : ℕ) : Polynomial ℤ :=
    ∑ j ∈ Finset.range (Dq + 1),
      Polynomial.C (P.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) * Polynomial.X ^ j
  have hQ_coeff : ∀ i : ℕ, Q.coeff i = (slice i).eval Bq := by
    intro i
    have hP_eq : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) :=
      MvPolynomial.as_sum P
    have hQ_sum : Q = ∑ m ∈ P.support,
        Polynomial.C (P.coeff m * Bq ^ (m 1)) * Polynomial.X ^ (m 0) := by
      change evalQ P = _
      conv_lhs => rw [hP_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
      simp_rw [map_pow]
      have hprod : (m.prod fun k e => evalQ (MvPolynomial.X k) ^ e) =
          Polynomial.X ^ (m 0) * Polynomial.C (Bq ^ (m 1)) := by
        rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
        simp [Fin.prod_univ_two, evalQ, map_pow]
      have hC : evalQ (MvPolynomial.C (P.coeff m)) = Polynomial.C (P.coeff m) := by simp [evalQ]
      rw [hC, hprod, map_mul, mul_assoc, mul_comm (Polynomial.X ^ m 0), ← mul_assoc]
    rw [hQ_sum, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    simp only [slice, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
               Polynomial.eval_pow, Polynomial.eval_X]
    -- Match both sums over j ∈ range (Dq + 1)
    have hmatch :
        ∑ m ∈ P.support, (if i = m 0 then P.coeff m * Bq ^ m 1 else 0) =
        ∑ j ∈ Finset.range (Dq + 1), P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * Bq ^ j := by
      have h1 : ∀ j ∈ Finset.range (Dq + 1),
          P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * Bq ^ j =
          ∑ m ∈ P.support,
            if m = Finsupp.single 0 i + Finsupp.single 1 j then P.coeff m * Bq ^ m 1 else 0 := by
        intro j _
        set m₀ := Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j
        have hm0_0 : m₀ 0 = i := by simp [m₀]
        have hm0_1 : m₀ 1 = j := by simp [m₀]
        by_cases hmem : m₀ ∈ P.support
        · rw [Finset.sum_eq_single m₀]
          · simp [hm0_1]
          · intro m _ hne; simp [hne]
          · intro hnot; exact absurd hmem hnot
        · rw [Finset.sum_eq_zero]
          · have h0 : P.coeff m₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
            simp [h0]
          · intro m hm
            have hne : m ≠ m₀ := fun h => hmem (h ▸ hm)
            simp [hne]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
        ext k; fin_cases k <;> simp
      by_cases hi : i = m 0
      · rw [ite_eq_left hi, Finset.sum_eq_single (m 1)]
        · rw [ite_eq_left (by rw [hi]; exact hm_eq)]
        · intro j _ hj
          rw [ite_eq_right]
          intro heq
          have := congrArg (fun f => f 1) heq
          simp at this
          exact hj this.symm
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg_q m hm))) hnot
      · rw [ite_eq_right hi]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [ite_eq_right]
        intro heq
        have := congrArg (fun f => f 0) heq
        simp at this
        exact hi this.symm
    exact hmatch
  -- Bound 2 * |Q.coeff i| < Bx for every i
  have hQ_bound : ∀ i : ℕ, 2 * |Q.coeff i| < Bx := by
    intro i
    rw [hQ_coeff i]
    simp only [slice, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
               Polynomial.eval_pow, Polynomial.eval_X]
    have habs :
        |∑ j ∈ Finset.range (Dq + 1),
          P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * Bq ^ j| ≤
        ∑ j ∈ Finset.range (Dq + 1), ((M : ℤ) - 1) * Bq ^ j := by
      calc |∑ j ∈ Finset.range (Dq + 1),
              P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * Bq ^ j|
          ≤ ∑ j ∈ Finset.range (Dq + 1),
              |P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * Bq ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (Dq + 1), ((M : ℤ) - 1) * Bq ^ j := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_pos (pow_pos hBq j)]
            have hle : |P.coeff (Finsupp.single 0 i + Finsupp.single 1 j)| ≤ (M : ℤ) - 1 := by
              have := hcoeff (Finsupp.single 0 i + Finsupp.single 1 j); omega
            exact mul_le_mul_of_nonneg_right hle (le_of_lt (pow_pos hBq j))
    have hgeom := geom_sum_kronecker_bound M hM Dq
    dsimp only [Bx, Bq] at hgeom ⊢
    linarith
  have hQ0 : Q = 0 := poly_eq_zero_of_eval_eq_zero Q Bx hBx hQ_bound hQ_eval
  -- Hence every slice(i) vanishes at Bq, so every coefficient of slice(i) vanishes!
  have hslice0 : ∀ i : ℕ, slice i = 0 := by
    intro i
    apply poly_eq_zero_of_eval_eq_zero (slice i) Bq hBq
    · intro j
      simp only [slice, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j ≤ Dq
      · rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl]
          have := hcoeff (Finsupp.single 0 i + Finsupp.single 1 j)
          dsimp [Bq]; omega
        · intro k _ hkj; rw [ite_eq_right hkj.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
      · rw [Finset.sum_eq_zero]
        · simp [hBq]
        · intro k hk
          have hkj : j ≠ k := by have := Finset.mem_range.mp hk; omega
          rw [ite_eq_right hkj]
    · rw [← hQ_coeff i, hQ0, Polynomial.coeff_zero]
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hm : m ∈ P.support
  · have hj : m 1 ≤ Dq := hdeg_q m hm
    have hmeq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
      ext k; fin_cases k <;> simp
    have h0 := congrArg (fun p => p.coeff (m 1)) (hslice0 (m 0))
    simp only [slice, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
               Polynomial.coeff_zero] at h0
    rw [Finset.sum_eq_single (m 1)] at h0
    · rw [ite_eq_left rfl, ← hmeq] at h0; exact h0
    · intro k _ hk; rw [ite_eq_right hk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · exact MvPolynomial.notMem_support_iff.mp hm

/-! #### `l1Norm` and `degQ` Algebra on `MvPolynomial (Fin 2) ℤ` -/

noncomputable def l1Norm (P : MvPolynomial (Fin 2) ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs

lemma abs_coeff_le_l1Norm (P : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) :
    |P.coeff m| ≤ (l1Norm P : ℤ) := by
  by_cases hm : m ∈ P.support
  · have hle : (P.coeff m).natAbs ≤ l1Norm P :=
      Finset.single_le_sum (f := fun u => (P.coeff u).natAbs) (fun _ _ => Nat.zero_le _) hm
    have : |P.coeff m| = ((P.coeff m).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    rw [this]; exact_mod_cast hle
  · have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [h0, abs_zero]; exact Nat.cast_nonneg _

lemma l1Norm_zero : l1Norm 0 = 0 := by simp [l1Norm]

lemma l1Norm_neg (P : MvPolynomial (Fin 2) ℤ) : l1Norm (-P) = l1Norm P := by
  classical
  unfold l1Norm
  have hsupp : (-P).support = P.support := by
    ext m; simp [MvPolynomial.mem_support_iff]
  rw [hsupp]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

lemma l1Norm_add_le (P Q : MvPolynomial (Fin 2) ℤ) : l1Norm (P + Q) ≤ l1Norm P + l1Norm Q := by
  classical
  unfold l1Norm
  have hsub : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  calc ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs
      ≤ ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _
    _ = (∑ m ∈ P.support ∪ Q.support, (P.coeff m).natAbs) +
        (∑ m ∈ P.support ∪ Q.support, (Q.coeff m).natAbs) := Finset.sum_add_distrib
    _ = (∑ m ∈ P.support, (P.coeff m).natAbs) + (∑ m ∈ Q.support, (Q.coeff m).natAbs) := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun m _ hm => by
            simp [MvPolynomial.notMem_support_iff.mp hm]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun m _ hm => by
            simp [MvPolynomial.notMem_support_iff.mp hm]).symm

lemma l1Norm_sub_le (P Q : MvPolynomial (Fin 2) ℤ) : l1Norm (P - Q) ≤ l1Norm P + l1Norm Q := by
  rw [sub_eq_add_neg]; simpa [l1Norm_neg] using l1Norm_add_le P (-Q)

lemma l1Norm_C (c : ℤ) : l1Norm (MvPolynomial.C c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · unfold l1Norm
    have hs : (MvPolynomial.C c : MvPolynomial (Fin 2) ℤ).support = {0} := by
      ext m
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
      split_ifs with hm
      · simp [hm, hc]
      · simp [Ne.symm hm]
    rw [hs, Finset.sum_singleton, MvPolynomial.coeff_C]; simp

lemma l1Norm_monomial (m : Fin 2 →₀ ℕ) (c : ℤ) :
    l1Norm (MvPolynomial.monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · unfold l1Norm
    have hs : (MvPolynomial.monomial m c : MvPolynomial (Fin 2) ℤ).support = {m} := by
      ext u
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, Finset.mem_singleton]
      split_ifs with hmu
      · simp [hmu, hc]
      · simp [Ne.symm hmu]
    rw [hs, Finset.sum_singleton, MvPolynomial.coeff_monomial]; simp

lemma l1Norm_C_mul (c : ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    l1Norm (MvPolynomial.C c * P) = c.natAbs * l1Norm P := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · unfold l1Norm
    have hs : (MvPolynomial.C c * P).support = P.support := by
      ext m
      rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero_iff_left hc
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

lemma l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma l1Norm_mul_le (P Q : MvPolynomial (Fin 2) ℤ) : l1Norm (P * Q) ≤ l1Norm P * l1Norm Q := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
  rw [Finset.sum_mul]
  calc l1Norm (∑ m₁ ∈ P.support, MvPolynomial.monomial m₁ (P.coeff m₁) *
          ∑ m₂ ∈ Q.support, MvPolynomial.monomial m₂ (Q.coeff m₂))
      ≤ ∑ m₁ ∈ P.support, l1Norm (MvPolynomial.monomial m₁ (P.coeff m₁) *
          ∑ m₂ ∈ Q.support, MvPolynomial.monomial m₂ (Q.coeff m₂)) := l1Norm_sum_le _ _
    _ ≤ ∑ m₁ ∈ P.support, ∑ m₂ ∈ Q.support,
          l1Norm (MvPolynomial.monomial m₁ (P.coeff m₁) * MvPolynomial.monomial m₂ (Q.coeff m₂)) := by
        refine Finset.sum_le_sum fun m₁ _ => ?_
        rw [Finset.mul_sum]; exact l1Norm_sum_le _ _
    _ = ∑ m₁ ∈ P.support, ∑ m₂ ∈ Q.support, (P.coeff m₁).natAbs * (Q.coeff m₂).natAbs := by
        refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
        rw [MvPolynomial.monomial_mul_monomial, l1Norm_monomial, Int.natAbs_mul]
    _ = l1Norm P * l1Norm Q := by
        unfold l1Norm; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => (Finset.mul_sum _ _ _).symm

lemma degQ_add_le {P Q : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) (hQ : ∀ m ∈ Q.support, m 1 ≤ D) :
    ∀ m ∈ (P + Q).support, m 1 ≤ D := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

lemma degQ_neg_le {P : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) : ∀ m ∈ (-P).support, m 1 ≤ D := by
  intro m hm
  apply hP m
  simpa [MvPolynomial.mem_support_iff] using hm

lemma degQ_sub_le {P Q : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) (hQ : ∀ m ∈ Q.support, m 1 ≤ D) :
    ∀ m ∈ (P - Q).support, m 1 ≤ D := by
  rw [sub_eq_add_neg]; exact degQ_add_le hP (degQ_neg_le hQ)

lemma degQ_C_mul_le (c : ℤ) {P : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) : ∀ m ∈ (MvPolynomial.C c * P).support, m 1 ≤ D := by
  intro m hm
  apply hP m
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)

lemma degQ_mul_le {P Q : MvPolynomial (Fin 2) ℤ} {D₁ D₂ : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D₁) (hQ : ∀ m ∈ Q.support, m 1 ≤ D₂) :
    ∀ m ∈ (P * Q).support, m 1 ≤ D₁ + D₂ := by
  classical
  intro m hm
  have hmem := MvPolynomial.support_mul P Q hm
  rcases Finset.mem_add.mp hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  exact Nat.add_le_add (hP m₁ hm₁) (hQ m₂ hm₂)

lemma degQ_C_le (c : ℤ) (D : ℕ) : ∀ m ∈ (MvPolynomial.C c : MvPolynomial (Fin 2) ℤ).support, m 1 ≤ D := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h0
  · subst h0; simp
  · exact absurd rfl hm

/-! #### Computable Dense Bivariate Polynomials `BPoly` and Sound Bridges -/

abbrev UPoly := List ℤ
abbrev BPoly := List UPoly

def upolyEval (q : ℤ) : UPoly → ℤ
  | [] => 0
  | a :: as => a + q * upolyEval q as

def bpolyEval (x q : ℤ) : BPoly → ℤ
  | [] => 0
  | row :: rows => upolyEval q row + x * bpolyEval x q rows

def upolyDerivAux (k : ℕ) : UPoly → UPoly
  | [] => []
  | a :: as => ((k : ℤ) * a) :: upolyDerivAux (k + 1) as

def upolyDeriv : UPoly → UPoly
  | [] => []
  | _ :: as => upolyDerivAux 1 as

def bpolyDxAux (k : ℕ) : BPoly → BPoly
  | [] => []
  | row :: rows => row.map (fun a => (k : ℤ) * a) :: bpolyDxAux (k + 1) rows

def bpolyDx : BPoly → BPoly
  | [] => []
  | _ :: rows => bpolyDxAux 1 rows

def bpolyDq (p : BPoly) : BPoly := p.map upolyDeriv

def upolyL1 : UPoly → ℕ
  | [] => 0
  | a :: as => a.natAbs + upolyL1 as

def bpolyL1 : BPoly → ℕ
  | [] => 0
  | row :: rows => upolyL1 row + bpolyL1 rows

def bpolyMaxQDeg : BPoly → ℕ
  | [] => 0
  | row :: rows => max row.length (bpolyMaxQDeg rows)

noncomputable def upolyToMv : UPoly → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | a :: as => MvPolynomial.C a + MvPolynomial.X 1 * upolyToMv as

noncomputable def bpolyToMv : BPoly → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | row :: rows => upolyToMv row + MvPolynomial.X 0 * bpolyToMv rows

lemma upolyEval_eq_eval (q : ℤ) (x : ℤ) :
    ∀ u : UPoly, upolyEval q u = MvPolynomial.eval ![x, q] (upolyToMv u)
  | [] => by simp [upolyEval, upolyToMv]
  | a :: as => by
      simp [upolyEval, upolyToMv, upolyEval_eq_eval q x as]

lemma bpolyEval_eq_eval (x q : ℤ) :
    ∀ p : BPoly, bpolyEval x q p = MvPolynomial.eval ![x, q] (bpolyToMv p)
  | [] => by simp [bpolyEval, bpolyToMv]
  | row :: rows => by
      simp [bpolyEval, bpolyToMv, upolyEval_eq_eval q x row, bpolyEval_eq_eval x q rows]

/-! #### Partial Derivatives `mvDeriv` on `MvPolynomial (Fin 2) ℤ` -/

noncomputable def mvDeriv (i : Fin 2) (P : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  P.coeff.sum fun m c =>
    if m i = 0 then 0
    else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : ℤ) * c)

lemma mvDeriv_zero (i : Fin 2) : mvDeriv i 0 = 0 := by
  simp [mvDeriv, AddMonoidAlgebra.coeff_zero]

lemma mvDeriv_monomial (i : Fin 2) (m : Fin 2 →₀ ℕ) (c : ℤ) :
    mvDeriv i (MvPolynomial.monomial m c) =
    if m i = 0 then 0
    else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : ℤ) * c) := by
  unfold mvDeriv
  rw [MvPolynomial.sum_monomial_eq]
  split_ifs <;> simp

lemma mvDeriv_add (i : Fin 2) (P Q : MvPolynomial (Fin 2) ℤ) :
    mvDeriv i (P + Q) = mvDeriv i P + mvDeriv i Q := by
  unfold mvDeriv
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun m => by split_ifs <;> simp) (fun m a b => ?_)
  split_ifs with h
  · simp
  · rw [mul_add, map_add]

lemma mvDeriv_sum {ι : Type*} (i : Fin 2) (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    mvDeriv i (∑ k ∈ s, f k) = ∑ k ∈ s, mvDeriv i (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvDeriv_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, mvDeriv_add, ih]

lemma mvDeriv_C (i : Fin 2) (c : ℤ) : mvDeriv i (MvPolynomial.C c) = 0 := by
  have : (MvPolynomial.C c : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 c := rfl
  rw [this, mvDeriv_monomial]; simp

lemma mvDeriv_X_self (i : Fin 2) : mvDeriv i (MvPolynomial.X i) = 1 := by
  have : (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
  rw [this, mvDeriv_monomial]; simp [MvPolynomial.monomial_zero']

lemma mvDeriv_X_of_ne {i j : Fin 2} (h : j ≠ i) : mvDeriv i (MvPolynomial.X j) = 0 := by
  have : (MvPolynomial.X j : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial (Finsupp.single j 1) 1 := rfl
  rw [this, mvDeriv_monomial]; simp [h]

lemma mvDeriv_mul (i : Fin 2) (P Q : MvPolynomial (Fin 2) ℤ) :
    mvDeriv i (P * Q) = mvDeriv i P * Q + P * mvDeriv i Q := by
  have hmon : ∀ (m₁ m₂ : Fin 2 →₀ ℕ) (c₁ c₂ : ℤ),
      mvDeriv i (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂) =
      mvDeriv i (MvPolynomial.monomial m₁ c₁) * MvPolynomial.monomial m₂ c₂ +
      MvPolynomial.monomial m₁ c₁ * mvDeriv i (MvPolynomial.monomial m₂ c₂) := by
    intro m₁ m₂ c₁ c₂
    rw [MvPolynomial.monomial_mul_monomial, mvDeriv_monomial, mvDeriv_monomial, mvDeriv_monomial]
    by_cases h1 : m₁ i = 0 <;> by_cases h2 : m₂ i = 0
    · simp [h1, h2]
    · have hsub : m₁ + m₂ - Finsupp.single i 1 = m₁ + (m₂ - Finsupp.single i 1) := by
        ext k; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega
      simp only [h1, h2, ↓reduceIte, zero_mul, zero_add, MvPolynomial.monomial_mul_monomial, hsub,
                 Finsupp.add_apply]
      congr 1; ring
    · have hsub : m₁ + m₂ - Finsupp.single i 1 = (m₁ - Finsupp.single i 1) + m₂ := by
        ext k; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega
      simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, MvPolynomial.monomial_mul_monomial, hsub,
                 Finsupp.add_apply]
      congr 1; ring
    · have h12 : m₁ i + m₂ i ≠ 0 := by omega
      have hsub1 : m₁ + m₂ - Finsupp.single i 1 = (m₁ - Finsupp.single i 1) + m₂ := by
        ext k; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega
      have hsub2 : m₁ + m₂ - Finsupp.single i 1 = m₁ + (m₂ - Finsupp.single i 1) := by
        ext k; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega
      simp only [h1, h2, ↓reduceIte, MvPolynomial.monomial_mul_monomial, ← hsub1, ← hsub2, ← map_add,
                 Finsupp.add_apply, h12, Nat.cast_add]
      congr 1; ring
  conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
  conv_rhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
  rw [Finset.sum_mul, mvDeriv_sum, mvDeriv_sum, mvDeriv_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [mvDeriv_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₂ _ => hmon m₁ m₂ _ _

lemma mvDeriv_C_mul (i : Fin 2) (c : ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    mvDeriv i (MvPolynomial.C c * P) = MvPolynomial.C c * mvDeriv i P := by
  rw [mvDeriv_mul, mvDeriv_C, zero_mul, zero_add]

lemma mvDeriv_sub (i : Fin 2) (P Q : MvPolynomial (Fin 2) ℤ) :
    mvDeriv i (P - Q) = mvDeriv i P - mvDeriv i Q := by
  have hneg : mvDeriv i (-Q) = -mvDeriv i Q := by
    have : -Q = MvPolynomial.C (-1 : ℤ) * Q := by simp
    rw [this, mvDeriv_C_mul]; simp
  rw [sub_eq_add_neg, mvDeriv_add, hneg, ← sub_eq_add_neg]

lemma upolyToMv_derivAux (k : ℕ) : ∀ u : UPoly,
    upolyToMv (upolyDerivAux k u) =
    MvPolynomial.C (k : ℤ) * upolyToMv u + MvPolynomial.X 1 * mvDeriv 1 (upolyToMv u)
  | [] => by simp [upolyDerivAux, upolyToMv, mvDeriv_zero]
  | a :: as => by
      simp only [upolyDerivAux, upolyToMv, mvDeriv_add, mvDeriv_mul, mvDeriv_C,
                 mvDeriv_X_self, zero_add, one_mul]
      rw [upolyToMv_derivAux (k + 1) as]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one]
      ring

lemma upolyToMv_deriv : ∀ u : UPoly,
    upolyToMv (upolyDeriv u) = mvDeriv 1 (upolyToMv u)
  | [] => by simp [upolyDeriv, upolyToMv, mvDeriv_zero]
  | a :: as => by
      simp only [upolyDeriv, upolyToMv, mvDeriv_add, mvDeriv_mul, mvDeriv_C,
                 mvDeriv_X_self, zero_add, one_mul]
      rw [upolyToMv_derivAux 1 as]
      simp

lemma pderiv_zero_upolyToMv : ∀ u : UPoly, mvDeriv 0 (upolyToMv u) = 0
  | [] => by simp [upolyToMv, mvDeriv_zero]
  | a :: as => by
      simp only [upolyToMv, mvDeriv_add, mvDeriv_mul, mvDeriv_C,
                 mvDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_zero_upolyToMv as,
                 zero_mul, mul_zero, add_zero]

lemma bpolyToMv_dxAux (k : ℕ) : ∀ p : BPoly,
    bpolyToMv (bpolyDxAux k p) =
    MvPolynomial.C (k : ℤ) * bpolyToMv p + MvPolynomial.X 0 * mvDeriv 0 (bpolyToMv p)
  | [] => by simp [bpolyDxAux, bpolyToMv, mvDeriv_zero]
  | row :: rows => by
      have hmap : ∀ (c : ℤ) (u : UPoly), upolyToMv (u.map (fun a => c * a)) =
          MvPolynomial.C c * upolyToMv u := by
        intro c u; induction u with
        | nil => simp [upolyToMv]
        | cons a as ih => simp [upolyToMv, ih, map_mul]; ring
      simp only [bpolyDxAux, bpolyToMv, hmap, mvDeriv_add, mvDeriv_mul, pderiv_zero_upolyToMv,
                 mvDeriv_X_self, zero_add, one_mul]
      rw [bpolyToMv_dxAux (k + 1) rows]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

lemma bpolyToMv_dx : ∀ p : BPoly,
    bpolyToMv (bpolyDx p) = mvDeriv 0 (bpolyToMv p)
  | [] => by simp [bpolyDx, bpolyToMv, mvDeriv_zero]
  | row :: rows => by
      simp only [bpolyDx, bpolyToMv, mvDeriv_add, mvDeriv_mul, pderiv_zero_upolyToMv,
                 mvDeriv_X_self, zero_add, one_mul]
      rw [bpolyToMv_dxAux 1 rows]
      simp

lemma bpolyToMv_dq : ∀ p : BPoly,
    bpolyToMv (bpolyDq p) = mvDeriv 1 (bpolyToMv p)
  | [] => by simp [bpolyDq, bpolyToMv, mvDeriv_zero]
  | row :: rows => by
      simp only [bpolyDq, List.map_cons, bpolyToMv, upolyToMv_deriv, mvDeriv_add, mvDeriv_mul,
                 mvDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_mul, zero_add]
      change mvDeriv 1 (upolyToMv row) + MvPolynomial.X 0 * bpolyToMv (bpolyDq rows) = _
      rw [bpolyToMv_dq rows]

lemma l1Norm_X (i : Fin 2) : l1Norm (MvPolynomial.X i) = 1 := by
  have : (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
  rw [this, l1Norm_monomial]; rfl

lemma l1Norm_upolyToMv_le : ∀ u : UPoly, l1Norm (upolyToMv u) ≤ upolyL1 u
  | [] => by simp [upolyToMv, upolyL1, l1Norm_zero]
  | a :: as => by
      simp only [upolyToMv, upolyL1]
      calc l1Norm (MvPolynomial.C a + MvPolynomial.X 1 * upolyToMv as)
          ≤ l1Norm (MvPolynomial.C a) + l1Norm (MvPolynomial.X 1 * upolyToMv as) := l1Norm_add_le _ _
        _ ≤ a.natAbs + l1Norm (MvPolynomial.X 1) * l1Norm (upolyToMv as) := by
            rw [l1Norm_C]; exact Nat.add_le_add_left (l1Norm_mul_le _ _) _
        _ ≤ a.natAbs + upolyL1 as := by
            rw [l1Norm_X, one_mul]; exact Nat.add_le_add_left (l1Norm_upolyToMv_le as) _

lemma l1Norm_bpolyToMv_le : ∀ p : BPoly, l1Norm (bpolyToMv p) ≤ bpolyL1 p
  | [] => by simp [bpolyToMv, bpolyL1, l1Norm_zero]
  | row :: rows => by
      simp only [bpolyToMv, bpolyL1]
      calc l1Norm (upolyToMv row + MvPolynomial.X 0 * bpolyToMv rows)
          ≤ l1Norm (upolyToMv row) + l1Norm (MvPolynomial.X 0 * bpolyToMv rows) := l1Norm_add_le _ _
        _ ≤ upolyL1 row + l1Norm (MvPolynomial.X 0) * l1Norm (bpolyToMv rows) :=
            Nat.add_le_add (l1Norm_upolyToMv_le row) (l1Norm_mul_le _ _)
        _ ≤ upolyL1 row + bpolyL1 rows := by
            rw [l1Norm_X, one_mul]; exact Nat.add_le_add_left (l1Norm_bpolyToMv_le rows) _

lemma degQ_upolyToMv_le : ∀ u : UPoly, ∀ m ∈ (upolyToMv u).support, m 1 ≤ u.length
  | [] => by simp [upolyToMv]
  | a :: as => by
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact (degQ_C_le a _ m h1)
      · have hmul := MvPolynomial.support_mul (MvPolynomial.X 1) (upolyToMv as) h2
        rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        have hm1 : m₁ = Finsupp.single 1 1 := by
          have : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
              {Finsupp.single 1 1} := by
            ext u; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
          rw [this, Finset.mem_singleton] at hm₁; exact hm₁
        rw [hm1]; simp only [Finsupp.add_apply, Finsupp.single_eq_same, List.length_cons]
        have := degQ_upolyToMv_le as m₂ hm₂
        omega

lemma degQ_bpolyToMv_le : ∀ p : BPoly, ∀ m ∈ (bpolyToMv p).support, m 1 ≤ bpolyMaxQDeg p
  | [] => by simp [bpolyToMv]
  | row :: rows => by
      intro m hm
      simp only [bpolyMaxQDeg]
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact (degQ_upolyToMv_le row m h1).trans (le_max_left _ _)
      · have hmul := MvPolynomial.support_mul (MvPolynomial.X 0) (bpolyToMv rows) h2
        rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        have hm1 : m₁ = Finsupp.single 0 1 := by
          have : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
              {Finsupp.single 0 1} := by
            ext u; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
          rw [this, Finset.mem_singleton] at hm₁; exact hm₁
        rw [hm1]; simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, zero_add]
        exact (degQ_bpolyToMv_le rows m₂ hm₂).trans (le_max_right _ _)

/-! #### Embedding `MvPolynomial (Fin 2) ℤ →+* WeylA2Param ℤ ħ` & Leibniz Rules -/

noncomputable def mvToWeyl (ħ : ℤ) : MvPolynomial (Fin 2) ℤ →+* WeylA2Param ℤ ħ where
  toFun P := P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ c
  map_zero' := by simp [AddMonoidAlgebra.coeff_zero]
  map_one' := by
    have : (1 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 1 := rfl
    rw [this, MvPolynomial.sum_monomial_eq (by simp)]
    rfl
  map_add' P Q := by
    rw [AddMonoidAlgebra.coeff_add]
    refine Finsupp.sum_add_index' (fun _ => WeylA2Param.single_zero _)
      (fun m a b => WeylA2Param.single_add _ a b)
  map_mul' P Q := by
    have hmon : ∀ (m₁ m₂ : Fin 2 →₀ ℕ) (c₁ c₂ : ℤ),
        (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂).coeff.sum
          (fun m c => WeylA2Param.single (ħ := ħ) ⟨m 0, m 1, 0, 0⟩ c) =
        WeylA2Param.single ⟨m₁ 0, m₁ 1, 0, 0⟩ c₁ * WeylA2Param.single ⟨m₂ 0, m₂ 1, 0, 0⟩ c₂ := by
      intro m₁ m₂ c₁ c₂
      rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.sum_monomial_eq (by simp)]
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2Param.embedInvX_single, WeylA2InvXParam.single_mul_single]
      unfold WeylA2InvXParam.mulMonom WeylA2InvXParam.pbwCoeff Monom4.shift PolyMonom4.toMonom4
      simp [WeylA2InvXParam.smul_single]
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ),
        (∑ i ∈ s, f i).coeff.sum (fun m c => WeylA2Param.single (ħ := ħ) ⟨m 0, m 1, 0, 0⟩ c) =
        ∑ i ∈ s, (f i).coeff.sum (fun m c => WeylA2Param.single (ħ := ħ) ⟨m 0, m 1, 0, 0⟩ c) := by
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

@[simp] lemma mvToWeyl_C (ħ : ℤ) (c : ℤ) :
    mvToWeyl ħ (MvPolynomial.C c) = algebraMap ℤ (WeylA2Param ℤ ħ) c := by
  have : (MvPolynomial.C c : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 c := rfl
  change (MvPolynomial.monomial 0 c).coeff.sum (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]; rfl

@[simp] lemma mvToWeyl_X0 (ħ : ℤ) : mvToWeyl ħ (MvPolynomial.X 0) = WeylA2Param.X := by
  have : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  change (MvPolynomial.monomial (Finsupp.single 0 1) 1).coeff.sum
    (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  simp [WeylA2Param.X]

@[simp] lemma mvToWeyl_X1 (ħ : ℤ) : mvToWeyl ħ (MvPolynomial.X 1) = WeylA2Param.Q := by
  have : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
  change (MvPolynomial.monomial (Finsupp.single 1 1) 1).coeff.sum
    (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  simp [WeylA2Param.Q]

lemma P_mul_mvToWeyl (ħ : ℤ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2Param.P : WeylA2Param ℤ ħ) * mvToWeyl ħ f =
    mvToWeyl ħ f * WeylA2Param.P +
      algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [mvToWeyl_C, mvDeriv_C, map_zero, mul_zero, add_zero]
    exact (Algebra.commutes a _).symm
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul, ihp, ihq, mvDeriv_add]; abel
  | mul_X p i ihp =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hPX : (WeylA2Param.P : WeylA2Param ℤ ħ) * WeylA2Param.X =
          WeylA2Param.X * WeylA2Param.P + algebraMap ℤ (WeylA2Param ℤ ħ) ħ :=
        sub_eq_iff_eq_add'.mp (WeylA2Param.bracket_P_X (R := ℤ) (ħ := ħ))
      rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvToWeyl_X0, hPX, mul_add,
          mvDeriv_mul, mvDeriv_X_self, mul_one, map_add, map_mul, mvToWeyl_X0, mul_add,
          ← mul_assoc (mvToWeyl ħ p), mul_assoc (algebraMap ℤ _ ħ),
          Algebra.commutes ħ (mvToWeyl ħ p)]
      abel
    · rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvToWeyl_X1, WeylA2Param.comm_P_Q,
          mvDeriv_mul, mvDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero,
          map_mul, mvToWeyl_X1, ← mul_assoc, ← mul_assoc]

lemma Z_mul_mvToWeyl (ħ : ℤ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2Param.Z : WeylA2Param ℤ ħ) * mvToWeyl ħ f =
    mvToWeyl ħ f * WeylA2Param.Z +
      algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [mvToWeyl_C, mvDeriv_C, map_zero, mul_zero, add_zero]
    exact (Algebra.commutes a _).symm
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul, ihp, ihq, mvDeriv_add]; abel
  | mul_X p i ihp =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvToWeyl_X0, WeylA2Param.comm_Z_X,
          mvDeriv_mul, mvDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
          map_mul, mvToWeyl_X0, ← mul_assoc, ← mul_assoc]
    · have hZQ : (WeylA2Param.Z : WeylA2Param ℤ ħ) * WeylA2Param.Q =
          WeylA2Param.Q * WeylA2Param.Z + algebraMap ℤ (WeylA2Param ℤ ħ) ħ :=
        sub_eq_iff_eq_add'.mp (WeylA2Param.bracket_Z_Q (R := ℤ) (ħ := ħ))
      rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvToWeyl_X1, hZQ, mul_add,
          mvDeriv_mul, mvDeriv_X_self, mul_one, map_add, map_mul, mvToWeyl_X1, mul_add,
          ← mul_assoc (mvToWeyl ħ p), mul_assoc (algebraMap ℤ _ ħ),
          Algebra.commutes ħ (mvToWeyl ħ p)]
      abel

end DC2Minimal.PBW
