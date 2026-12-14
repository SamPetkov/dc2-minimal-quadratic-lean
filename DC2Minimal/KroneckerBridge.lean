module

public import DC2Minimal.CanonicalWeylA2

@[expose] public section

/-!
# Kronecker Verification Bridge for Quadratic-Momentum Operators & Localized Involution

This module builds the **100% pure-kernel (ZERO `native_decide`, ZERO `sorry`, ZERO extra axioms)**
Kronecker evaluation bridge on top of `CanonicalWeylA2`:

1. **Global Kronecker Base** (`KRON_M = 2^1000`, `KRON_BQ = 2^1001`, `KRON_DQ = 46`,
   `KRON_BX = (2^1001)^47`) constructed with structurally recursive powers so Lean's kernel
   evaluates them cleanly with zero warnings.
2. **Projective `tildeTau` Polynomial Shift** `tauShiftBpoly N p` representing `x^N p(-x, q + 2/x)`
   together with its exact linear-time Horner evaluator `bpolyEvalT N Bx Bq` and `l1Norm` / `degQ`
   soundness bounds.
3. **Quadratic-Momentum Operator Algebra (`MvQuadOp`, `FormalQuadOp`)**:
   - Exact normal-ordered expansion of `[A, B]` in `WeylA2Param ℤ ħ` into 10 bivariate polynomial
     slots `(c, d)` (`c + d ≤ 3`).
   - Computable jet evaluator (`SlotJet`, `QuadJet`, `FormalJet`) evaluating all 10 commutator slots
     at `(KRON_BX, KRON_BQ)` using a single `bpolyEval` pass per base polynomial.
   - Soundness theorem `formalQuadOp_comm_of_kron` deducing exact commutator equality in
     `WeylA2Param ℤ ħ` from `Bool` Kronecker checks.
4. **4-Point Formal-`ħ` Interpolation Theorem (`formalQuadOp_comm_formal_Q`)**:
   - Deduces exact all-orders commutators in `WeylA2Formal ℚ = A₂(ℚ[ħ])` from the four integer
     specializations `ħ ∈ {1, -1, 2, -2}` via a 4×4 Vandermonde uniqueness proof (`linarith`).
   - Specializes directly to canonical `WeylA2 ℚ` (`ħ = 1`).
5. **Localized Involution `tildeTau` Soundness in `WeylA2InvX ℚ`**:
   - Proves all 6 Weyl relations from a single Kronecker polynomial identity.
   - Proves involutivity `tildeTau ∘ tildeTau = id` from two Kronecker polynomial identities.
   - Proves `tildeTau (embedInvX G) = embedInvX G` for any `FormalQuadOp` from 6 cleared
     Kronecker polynomial identities.
-/

namespace DC2Minimal.PBW

/-! ### Section 1: Global Kronecker Constants & Structurally Recursive Powers -/

def natPowNat (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => a * natPowNat a n

lemma natPowNat_eq (a : ℕ) : ∀ n : ℕ, natPowNat a n = a ^ n
  | 0 => rfl
  | n + 1 => by simp only [natPowNat, natPowNat_eq a n, pow_succ']

def pow2_10 : ℕ := 1024
def pow2_100 : ℕ := natPowNat pow2_10 10
def KRON_M : ℕ := natPowNat pow2_100 10
def KRON_BQ : ℤ := 2 * (KRON_M : ℤ)
def KRON_DQ : ℕ := 46
def KRON_BX : ℤ := intPowNat KRON_BQ 47

def pow2_470 : ℕ := natPowNat pow2_100 4 * natPowNat pow2_10 7
def pow2_477 : ℕ := 128 * pow2_470
def pow2_480 : ℕ := 8 * pow2_477
def pow2_480_sq : ℕ := pow2_480 * pow2_480
def pow2_180 : ℕ := pow2_100 * natPowNat pow2_10 8

lemma pow2_10_eq : pow2_10 = 2 ^ 10 := by decide

lemma pow2_100_eq : pow2_100 = 2 ^ 100 := by
  unfold pow2_100; rw [natPowNat_eq, pow2_10_eq, ← pow_mul]

lemma KRON_M_eq : KRON_M = 2 ^ 1000 := by
  unfold KRON_M; rw [natPowNat_eq, pow2_100_eq, ← pow_mul]

lemma pow2_470_eq : pow2_470 = 2 ^ 470 := by
  unfold pow2_470; simp only [natPowNat_eq, pow2_100_eq, pow2_10_eq, ← pow_mul, ← pow_add]

lemma pow2_477_eq : pow2_477 = 2 ^ 477 := by
  unfold pow2_477; rw [pow2_470_eq, show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add]

lemma pow2_480_eq : pow2_480 = 2 ^ 480 := by
  unfold pow2_480; rw [pow2_477_eq, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]

lemma pow2_480_sq_eq : pow2_480_sq = 2 ^ 960 := by
  unfold pow2_480_sq; rw [pow2_480_eq, ← pow_add]

lemma pow2_180_eq : pow2_180 = 2 ^ 180 := by
  unfold pow2_180; simp only [natPowNat_eq, pow2_100_eq, pow2_10_eq, ← pow_mul, ← pow_add]

lemma KRON_M_pos : 0 < KRON_M := by
  rw [KRON_M_eq]; positivity

lemma KRON_BX_eq : KRON_BX = (2 * (KRON_M : ℤ)) ^ (KRON_DQ + 1) := by
  unfold KRON_BX KRON_BQ KRON_DQ
  exact intPowNat_eq_pow (2 * (KRON_M : ℤ)) 47

lemma mvPoly2_eq_zero_of_kron (P : MvPolynomial (Fin 2) ℤ)
    (hdeg : ∀ m ∈ P.support, m 1 ≤ KRON_DQ)
    (hl1 : l1Norm P < KRON_M)
    (heval : MvPolynomial.eval ![KRON_BX, KRON_BQ] P = 0) : P = 0 := by
  apply mvPoly2_eq_zero_of_eval_eq_zero P KRON_DQ KRON_M KRON_M_pos hdeg
  · intro m
    exact lt_of_le_of_lt (abs_coeff_le_l1Norm P m) (by exact_mod_cast hl1)
  · rwa [← KRON_BX_eq]

lemma comm_slot_bound_lt_KRON_M {x t : ℕ} (hx : x ≤ 200 * pow2_480_sq) (ht : t < pow2_480_sq) :
    x + t < KRON_M := by
  have hM : KRON_M = 2 ^ 40 * pow2_480_sq := by
    rw [KRON_M_eq, pow2_480_sq_eq, ← pow_add]
  have hpos : 0 < pow2_480_sq := by rw [pow2_480_sq_eq]; positivity
  rw [hM]
  have h201 : 201 < 2 ^ 40 := by decide
  nlinarith

lemma pow2_180_mul_lt_KRON_M {k : ℕ} (hk : k < 2 ^ 10) : k * pow2_180 < KRON_M := by
  rw [pow2_180_eq, KRON_M_eq]
  have hsplit : (2 : ℕ) ^ 1000 = 2 ^ 820 * 2 ^ 180 := by rw [← pow_add]
  rw [hsplit]
  have hle : (2 : ℕ) ^ 10 ≤ 2 ^ 820 := pow_le_pow_right₀ (by decide) (by decide)
  have hlt : k < 2 ^ 820 := lt_of_lt_of_le hk hle
  exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)

/-! ### Section 2: Extended `BPoly`, `mvDeriv`, `l1Norm`, `degQ`, and `tauShiftBpoly` Lemmas -/

lemma degQ_upolyToMv_le_sub_one : ∀ u : UPoly, ∀ m ∈ (upolyToMv u).support, m 1 ≤ u.length - 1
  | [] => by simp [upolyToMv]
  | [a] => by
      intro m hm
      simp only [upolyToMv, mul_zero, add_zero] at hm
      exact degQ_C_le a 0 m hm
  | a :: b :: bs => by
      intro m hm
      simp only [upolyToMv] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact degQ_C_le a _ m h1
      · have hmul := MvPolynomial.support_mul (MvPolynomial.X 1) (upolyToMv (b :: bs)) h2
        rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        have hm1 : m₁ = Finsupp.single 1 1 := by
          have : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
              {Finsupp.single 1 1} := by
            ext u; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
          rw [this, Finset.mem_singleton] at hm₁; exact hm₁
        rw [hm1]
        have ih := degQ_upolyToMv_le_sub_one (b :: bs) m₂ hm₂
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, List.length_cons] at ih ⊢
        omega

lemma degQ_bpolyToMv_le_sub_one : ∀ p : BPoly, ∀ m ∈ (bpolyToMv p).support, m 1 ≤ bpolyMaxQDeg p - 1
  | [] => by simp [bpolyToMv]
  | row :: rows => by
      intro m hm
      simp only [bpolyToMv] at hm
      simp only [bpolyMaxQDeg]
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · have := degQ_upolyToMv_le_sub_one row m h1; omega
      · have hmul := MvPolynomial.support_mul (MvPolynomial.X 0) (bpolyToMv rows) h2
        rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        have hm1 : m₁ = Finsupp.single 0 1 := by
          have : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
              {Finsupp.single 0 1} := by
            ext u; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
          rw [this, Finset.mem_singleton] at hm₁; exact hm₁
        rw [hm1]
        have ih := degQ_bpolyToMv_le_sub_one rows m₂ hm₂
        simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, zero_add]
        omega

lemma degQ_X0_pow_mul_le (k : ℕ) {P : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) :
    ∀ m ∈ (MvPolynomial.X 0 ^ k * P).support, m 1 ≤ D := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
      intro m hm
      rw [pow_succ', mul_assoc] at hm
      have hmul := MvPolynomial.support_mul (MvPolynomial.X 0) (MvPolynomial.X 0 ^ k * P) hm
      rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have hm1 : m₁ = Finsupp.single 0 1 := by
        have : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
            {Finsupp.single 0 1} := by
          ext u; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
        rw [this, Finset.mem_singleton] at hm₁; exact hm₁
      rw [hm1]
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, zero_add]
      exact ih m₂ hm₂

lemma l1Norm_X0_pow_mul_le (k : ℕ) (P : MvPolynomial (Fin 2) ℤ) :
    l1Norm (MvPolynomial.X 0 ^ k * P) ≤ l1Norm P := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_assoc]
      calc l1Norm (MvPolynomial.X 0 * (MvPolynomial.X 0 ^ k * P))
          ≤ l1Norm (MvPolynomial.X 0) * l1Norm (MvPolynomial.X 0 ^ k * P) := l1Norm_mul_le _ _
        _ = l1Norm (MvPolynomial.X 0 ^ k * P) := by rw [l1Norm_X, one_mul]
        _ ≤ l1Norm P := ih

lemma degQ_mvDeriv_le (i : Fin 2) {P : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) :
    ∀ m ∈ (mvDeriv i P).support, m 1 ≤ D := by
  classical
  intro m hm
  unfold mvDeriv Finsupp.sum at hm
  have hex : ∃ u ∈ P.support, m ∈ (if u i = 0 then (0 : MvPolynomial (Fin 2) ℤ)
      else MvPolynomial.monomial (u - Finsupp.single i 1) ((u i : ℤ) * P.coeff u)).support := by
    by_contra hall
    push Not at hall
    have h0 : (∑ u ∈ P.support, if u i = 0 then (0 : MvPolynomial (Fin 2) ℤ)
        else MvPolynomial.monomial (u - Finsupp.single i 1) ((u i : ℤ) * P.coeff u)).coeff m = 0 := by
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun u hu => MvPolynomial.notMem_support_iff.mp (hall u hu)
    exact MvPolynomial.mem_support_iff.mp hm h0
  rcases hex with ⟨u, hu, hmu⟩
  split_ifs at hmu with hui
  · simp at hmu
  · have hm_eq : m = u - Finsupp.single i 1 := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)] at hmu
      exact hmu rfl
    rw [hm_eq, Finsupp.tsub_apply]
    exact (Nat.sub_le _ _).trans (hP u hu)

lemma degQ_mono {P : MvPolynomial (Fin 2) ℤ} {D₁ D₂ : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D₁) (hle : D₁ ≤ D₂) :
    ∀ m ∈ P.support, m 1 ≤ D₂ :=
  fun m hm => (hP m hm).trans hle

/-! #### Projective `tildeTau` Polynomial Shift `tauShiftBpoly` and Computable Evaluator `bpolyEvalT` -/

noncomputable def tauShiftUpoly : ℕ → UPoly → MvPolynomial (Fin 2) ℤ
  | _, [] => 0
  | 0, a :: _ => MvPolynomial.C a
  | n + 1, a :: as =>
      MvPolynomial.C a * MvPolynomial.X 0 ^ (n + 1) +
        (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) * tauShiftUpoly n as

noncomputable def tauShiftBpoly (N : ℕ) : BPoly → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | row :: rows => tauShiftUpoly N row + (-MvPolynomial.X 0) * tauShiftBpoly N rows

lemma degQ_tauShiftUpoly_le : ∀ (N : ℕ) (u : UPoly),
    ∀ m ∈ (tauShiftUpoly N u).support, m 1 ≤ N
  | _, [] => by simp [tauShiftUpoly]
  | 0, a :: _ => by
      intro m hm; simp only [tauShiftUpoly] at hm; exact degQ_C_le a 0 m hm
  | n + 1, a :: as => by
      intro m hm
      simp only [tauShiftUpoly] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · have h0 : ∀ u ∈ (MvPolynomial.C a : MvPolynomial (Fin 2) ℤ).support, u 1 ≤ n + 1 :=
          degQ_C_le a (n + 1)
        rw [mul_comm] at h1
        exact degQ_X0_pow_mul_le (n + 1) h0 m h1
      · have hlin : ∀ u ∈ ((MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (2 : ℤ) :
            MvPolynomial (Fin 2) ℤ)).support, u 1 ≤ 1 := by
          apply degQ_add_le
          · intro u hu
            have h1x : ∀ v ∈ (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).support, v 1 ≤ 1 := by
              intro v hv
              have : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
                  {Finsupp.single 1 1} := by
                ext w; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
              rw [this, Finset.mem_singleton] at hv; rw [hv]; simp
            exact degQ_X0_pow_mul_le 1 h1x u (by simpa using hu)
          · exact degQ_C_le 2 1
        have := degQ_mul_le hlin (degQ_tauShiftUpoly_le n as) m h2
        omega

lemma degQ_tauShiftBpoly_le (N : ℕ) : ∀ p : BPoly,
    ∀ m ∈ (tauShiftBpoly N p).support, m 1 ≤ N
  | [] => by simp [tauShiftBpoly]
  | row :: rows => by
      intro m hm
      simp only [tauShiftBpoly] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact degQ_tauShiftUpoly_le N row m h1
      · have hneg : (-MvPolynomial.X (0 : Fin 2)) * tauShiftBpoly N rows =
            -(MvPolynomial.X 0 ^ 1 * tauShiftBpoly N rows) := by simp
        rw [hneg] at h2
        exact degQ_neg_le (degQ_X0_pow_mul_le 1 (degQ_tauShiftBpoly_le N rows)) m h2

lemma l1Norm_tauShiftUpoly_le : ∀ (N : ℕ) (u : UPoly),
    l1Norm (tauShiftUpoly N u) ≤ 3 ^ N * upolyL1 u
  | _, [] => by simp [tauShiftUpoly, upolyL1, l1Norm_zero]
  | 0, a :: as => by
      simp only [tauShiftUpoly, pow_zero, one_mul, upolyL1, l1Norm_C]
      omega
  | n + 1, a :: as => by
      simp only [tauShiftUpoly, upolyL1]
      have hlin : l1Norm (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (2 : ℤ)) ≤ 3 := by
        calc l1Norm (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (2 : ℤ))
            ≤ l1Norm (MvPolynomial.X 0 * MvPolynomial.X 1) + l1Norm (MvPolynomial.C (2 : ℤ)) :=
              l1Norm_add_le _ _
          _ ≤ l1Norm (MvPolynomial.X 0) * l1Norm (MvPolynomial.X 1) + 2 := by
              rw [l1Norm_C]; exact Nat.add_le_add_right (l1Norm_mul_le _ _) 2
          _ = 3 := by rw [l1Norm_X, l1Norm_X]
      have h1 : l1Norm (MvPolynomial.C a * MvPolynomial.X 0 ^ (n + 1)) ≤ a.natAbs := by
        rw [mul_comm]
        exact (l1Norm_X0_pow_mul_le (n + 1) (MvPolynomial.C a)).trans (by rw [l1Norm_C])
      have h2 : l1Norm ((MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) *
          tauShiftUpoly n as) ≤ 3 * (3 ^ n * upolyL1 as) := by
        calc l1Norm ((MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) * tauShiftUpoly n as)
            ≤ l1Norm (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) *
              l1Norm (tauShiftUpoly n as) := l1Norm_mul_le _ _
          _ ≤ 3 * (3 ^ n * upolyL1 as) := Nat.mul_le_mul hlin (l1Norm_tauShiftUpoly_le n as)
      have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      have hge : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      calc l1Norm (MvPolynomial.C a * MvPolynomial.X 0 ^ (n + 1) +
              (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) * tauShiftUpoly n as)
          ≤ l1Norm (MvPolynomial.C a * MvPolynomial.X 0 ^ (n + 1)) +
            l1Norm ((MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) * tauShiftUpoly n as) :=
              l1Norm_add_le _ _
        _ ≤ a.natAbs + 3 * (3 ^ n * upolyL1 as) := Nat.add_le_add h1 h2
        _ ≤ 3 ^ (n + 1) * a.natAbs + 3 ^ (n + 1) * upolyL1 as := by
              have hpos : 0 < 3 ^ (n + 1) := Nat.lt_of_lt_of_le Nat.zero_lt_one hge
              have h1' : a.natAbs ≤ 3 ^ (n + 1) * a.natAbs := Nat.le_mul_of_pos_left _ hpos
              exact Nat.add_le_add h1' (by rw [hpow, Nat.mul_assoc])
        _ = 3 ^ (n + 1) * (a.natAbs + upolyL1 as) := (Nat.mul_add _ _ _).symm

lemma l1Norm_tauShiftBpoly_le (N : ℕ) : ∀ p : BPoly,
    l1Norm (tauShiftBpoly N p) ≤ 3 ^ N * bpolyL1 p
  | [] => by simp [tauShiftBpoly, bpolyL1, l1Norm_zero]
  | row :: rows => by
      simp only [tauShiftBpoly, bpolyL1]
      have h2 : l1Norm ((-MvPolynomial.X 0) * tauShiftBpoly N rows) ≤ l1Norm (tauShiftBpoly N rows) := by
        have : (-MvPolynomial.X (0 : Fin 2)) * tauShiftBpoly N rows =
            -(MvPolynomial.X 0 ^ 1 * tauShiftBpoly N rows) := by simp
        rw [this, l1Norm_neg]
        exact l1Norm_X0_pow_mul_le 1 _
      calc l1Norm (tauShiftUpoly N row + (-MvPolynomial.X 0) * tauShiftBpoly N rows)
          ≤ l1Norm (tauShiftUpoly N row) + l1Norm ((-MvPolynomial.X 0) * tauShiftBpoly N rows) :=
              l1Norm_add_le _ _
        _ ≤ 3 ^ N * upolyL1 row + 3 ^ N * bpolyL1 rows :=
              Nat.add_le_add (l1Norm_tauShiftUpoly_le N row) (h2.trans (l1Norm_tauShiftBpoly_le N rows))
        _ = 3 ^ N * (upolyL1 row + bpolyL1 rows) := (Nat.mul_add _ _ _).symm

/-- Linear-time projective Horner helper returning `(eval (tauShiftUpoly (len - 1) u), Bx ^ len)`. -/
def upolyEvalHomogAux (Bx v : ℤ) : UPoly → ℤ × ℤ
  | [] => (0, 1)
  | a :: as =>
      let p := upolyEvalHomogAux Bx v as
      (a * p.2 + v * p.1, Bx * p.2)

lemma upolyEvalHomogAux_snd (Bx v : ℤ) : ∀ u : UPoly, (upolyEvalHomogAux Bx v u).2 = Bx ^ u.length
  | [] => by simp [upolyEvalHomogAux]
  | _ :: as => by
      simp only [upolyEvalHomogAux, List.length_cons, pow_succ', upolyEvalHomogAux_snd Bx v as]

lemma tauShiftUpoly_add (k : ℕ) : ∀ (n : ℕ) (u : UPoly), u.length ≤ n + 1 →
    tauShiftUpoly (n + k) u = MvPolynomial.X 0 ^ k * tauShiftUpoly n u
  | _, [], _ => by simp [tauShiftUpoly]
  | 0, [a], _ => by
      cases k with
      | zero => simp [tauShiftUpoly]
      | succ k => simp [tauShiftUpoly]; ring
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | n + 1, a :: as, hlen => by
      have hlen' : as.length ≤ n + 1 := by simp at hlen; omega
      have hstep : n + 1 + k = (n + k) + 1 := by omega
      rw [hstep]
      simp only [tauShiftUpoly]
      rw [tauShiftUpoly_add k n as hlen', pow_add]
      ring

lemma upolyEvalHomogAux_fst (Bx Bq : ℤ) : ∀ u : UPoly,
    (upolyEvalHomogAux Bx (Bx * Bq + 2) u).1 =
    MvPolynomial.eval ![Bx, Bq] (tauShiftUpoly (u.length - 1) u)
  | [] => by simp [upolyEvalHomogAux, tauShiftUpoly]
  | [a] => by simp [upolyEvalHomogAux, tauShiftUpoly]
  | a :: b :: bs => by
      have ih := upolyEvalHomogAux_fst Bx Bq (b :: bs)
      have hsnd := upolyEvalHomogAux_snd Bx (Bx * Bq + 2) (b :: bs)
      rw [upolyEvalHomogAux]
      dsimp only
      rw [ih, hsnd]
      simp only [List.length_cons, Nat.add_sub_cancel, tauShiftUpoly, map_add, map_mul, map_pow,
                 MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

def upolyEvalT (N : ℕ) (Bx Bq : ℤ) (u : UPoly) : ℤ :=
  intPowNat Bx (N + 1 - u.length) * (upolyEvalHomogAux Bx (Bx * Bq + 2) u).1

def bpolyEvalT (N : ℕ) (Bx Bq : ℤ) : BPoly → ℤ
  | [] => 0
  | row :: rows => upolyEvalT N Bx Bq row + (-Bx) * bpolyEvalT N Bx Bq rows

lemma upolyEvalT_eq_eval (N : ℕ) (Bx Bq : ℤ) (u : UPoly) (hlen : u.length ≤ N + 1) :
    upolyEvalT N Bx Bq u = MvPolynomial.eval ![Bx, Bq] (tauShiftUpoly N u) := by
  cases u with
  | nil => simp [upolyEvalT, upolyEvalHomogAux, tauShiftUpoly]
  | cons a as =>
      unfold upolyEvalT
      rw [intPowNat_eq_pow, upolyEvalHomogAux_fst]
      have hN : N = ((a :: as).length - 1) + (N + 1 - (a :: as).length) := by
        simp only [List.length_cons] at hlen ⊢; omega
      conv_rhs => rw [hN]
      rw [tauShiftUpoly_add (N + 1 - (a :: as).length) ((a :: as).length - 1) (a :: as) (by simp)]
      simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero]

lemma bpolyEvalT_eq_eval (N : ℕ) (Bx Bq : ℤ) : ∀ p : BPoly, bpolyMaxQDeg p ≤ N + 1 →
    bpolyEvalT N Bx Bq p = MvPolynomial.eval ![Bx, Bq] (tauShiftBpoly N p)
  | [], _ => by simp [bpolyEvalT, tauShiftBpoly]
  | row :: rows, hdeg => by
      simp only [bpolyMaxQDeg, max_le_iff] at hdeg
      simp only [bpolyEvalT, tauShiftBpoly, map_add, map_mul, map_neg, MvPolynomial.eval_X,
                 Matrix.cons_val_zero]
      rw [upolyEvalT_eq_eval N Bx Bq row hdeg.1, bpolyEvalT_eq_eval N Bx Bq rows hdeg.2]

/-! ### Section 3: Quadratic-Momentum Operator Algebra & Commutator Normal Form -/

lemma P2_mul_mvToWeyl (ħ : ℤ) (f : MvPolynomial (Fin 2) ℤ) :
    ((WeylA2Param.P : WeylA2Param ℤ ħ) * WeylA2Param.P) * mvToWeyl ħ f =
    mvToWeyl ħ f * (WeylA2Param.P * WeylA2Param.P) +
      algebraMap ℤ (WeylA2Param ℤ ħ) (2 * ħ) * mvToWeyl ħ (mvDeriv 0 f) * WeylA2Param.P +
      algebraMap ℤ (WeylA2Param ℤ ħ) (ħ * ħ) * mvToWeyl ħ (mvDeriv 0 (mvDeriv 0 f)) := by
  have h1 := P_mul_mvToWeyl ħ f
  have h2 := P_mul_mvToWeyl ħ (mvDeriv 0 f)
  calc ((WeylA2Param.P : WeylA2Param ℤ ħ) * WeylA2Param.P) * mvToWeyl ħ f
      = WeylA2Param.P * (WeylA2Param.P * mvToWeyl ħ f) := mul_assoc _ _ _
    _ = WeylA2Param.P * (mvToWeyl ħ f * WeylA2Param.P +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 f)) := by rw [h1]
    _ = (WeylA2Param.P * mvToWeyl ħ f) * WeylA2Param.P +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * (WeylA2Param.P * mvToWeyl ħ (mvDeriv 0 f)) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← Algebra.commutes ħ WeylA2Param.P, mul_assoc, mul_assoc]
    _ = (mvToWeyl ħ f * WeylA2Param.P +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 f)) * WeylA2Param.P +
        algebraMap ℤ (WeylA2Param ℤ ħ) ħ *
          (mvToWeyl ħ (mvDeriv 0 f) * WeylA2Param.P +
            algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 (mvDeriv 0 f))) := by
          rw [h1, h2]
    _ = mvToWeyl ħ f * (WeylA2Param.P * WeylA2Param.P) +
          (algebraMap ℤ (WeylA2Param ℤ ħ) ħ + algebraMap ℤ (WeylA2Param ℤ ħ) ħ) *
            mvToWeyl ħ (mvDeriv 0 f) * WeylA2Param.P +
          (algebraMap ℤ (WeylA2Param ℤ ħ) ħ * algebraMap ℤ (WeylA2Param ℤ ħ) ħ) *
            mvToWeyl ħ (mvDeriv 0 (mvDeriv 0 f)) := by
          simp only [add_mul, mul_add, mul_assoc]
          abel
    _ = _ := by
          rw [← map_add, ← two_mul, ← map_mul]

lemma PZ_mul_mvToWeyl (ħ : ℤ) (f : MvPolynomial (Fin 2) ℤ) :
    ((WeylA2Param.P : WeylA2Param ℤ ħ) * WeylA2Param.Z) * mvToWeyl ħ f =
    mvToWeyl ħ f * (WeylA2Param.P * WeylA2Param.Z) +
      algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 f) * WeylA2Param.Z +
      algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 f) * WeylA2Param.P +
      algebraMap ℤ (WeylA2Param ℤ ħ) (ħ * ħ) * mvToWeyl ħ (mvDeriv 0 (mvDeriv 1 f)) := by
  have hZ := Z_mul_mvToWeyl ħ f
  have hP := P_mul_mvToWeyl ħ f
  have hPq := P_mul_mvToWeyl ħ (mvDeriv 1 f)
  calc ((WeylA2Param.P : WeylA2Param ℤ ħ) * WeylA2Param.Z) * mvToWeyl ħ f
      = WeylA2Param.P * (WeylA2Param.Z * mvToWeyl ħ f) := mul_assoc _ _ _
    _ = WeylA2Param.P * (mvToWeyl ħ f * WeylA2Param.Z +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 f)) := by rw [hZ]
    _ = (WeylA2Param.P * mvToWeyl ħ f) * WeylA2Param.Z +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * (WeylA2Param.P * mvToWeyl ħ (mvDeriv 1 f)) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← Algebra.commutes ħ WeylA2Param.P, mul_assoc, mul_assoc]
    _ = (mvToWeyl ħ f * WeylA2Param.P +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 f)) * WeylA2Param.Z +
        algebraMap ℤ (WeylA2Param ℤ ħ) ħ *
          (mvToWeyl ħ (mvDeriv 1 f) * WeylA2Param.P +
            algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 (mvDeriv 1 f))) := by
          rw [hP, hPq]
    _ = _ := by
          rw [map_mul]
          simp only [add_mul, mul_add, mul_assoc]
          abel

lemma Z2_mul_mvToWeyl (ħ : ℤ) (f : MvPolynomial (Fin 2) ℤ) :
    ((WeylA2Param.Z : WeylA2Param ℤ ħ) * WeylA2Param.Z) * mvToWeyl ħ f =
    mvToWeyl ħ f * (WeylA2Param.Z * WeylA2Param.Z) +
      algebraMap ℤ (WeylA2Param ℤ ħ) (2 * ħ) * mvToWeyl ħ (mvDeriv 1 f) * WeylA2Param.Z +
      algebraMap ℤ (WeylA2Param ℤ ħ) (ħ * ħ) * mvToWeyl ħ (mvDeriv 1 (mvDeriv 1 f)) := by
  have h1 := Z_mul_mvToWeyl ħ f
  have h2 := Z_mul_mvToWeyl ħ (mvDeriv 1 f)
  calc ((WeylA2Param.Z : WeylA2Param ℤ ħ) * WeylA2Param.Z) * mvToWeyl ħ f
      = WeylA2Param.Z * (WeylA2Param.Z * mvToWeyl ħ f) := mul_assoc _ _ _
    _ = WeylA2Param.Z * (mvToWeyl ħ f * WeylA2Param.Z +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 f)) := by rw [h1]
    _ = (WeylA2Param.Z * mvToWeyl ħ f) * WeylA2Param.Z +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * (WeylA2Param.Z * mvToWeyl ħ (mvDeriv 1 f)) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← Algebra.commutes ħ WeylA2Param.Z, mul_assoc, mul_assoc]
    _ = (mvToWeyl ħ f * WeylA2Param.Z +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 f)) * WeylA2Param.Z +
        algebraMap ℤ (WeylA2Param ℤ ħ) ħ *
          (mvToWeyl ħ (mvDeriv 1 f) * WeylA2Param.Z +
            algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 (mvDeriv 1 f))) := by
          rw [h1, h2]
    _ = mvToWeyl ħ f * (WeylA2Param.Z * WeylA2Param.Z) +
          (algebraMap ℤ (WeylA2Param ℤ ħ) ħ + algebraMap ℤ (WeylA2Param ℤ ħ) ħ) *
            mvToWeyl ħ (mvDeriv 1 f) * WeylA2Param.Z +
          (algebraMap ℤ (WeylA2Param ℤ ħ) ħ * algebraMap ℤ (WeylA2Param ℤ ħ) ħ) *
            mvToWeyl ħ (mvDeriv 1 (mvDeriv 1 f)) := by
          simp only [add_mul, mul_add, mul_assoc]
          abel
    _ = _ := by
          rw [← map_add, ← two_mul, ← map_mul]

/-- Symbolic quadratic-momentum differential operator over `ℤ[x, q]`. -/
structure MvQuadOp where
  a20 : MvPolynomial (Fin 2) ℤ
  a11 : MvPolynomial (Fin 2) ℤ
  a02 : MvPolynomial (Fin 2) ℤ
  a10 : MvPolynomial (Fin 2) ℤ
  a01 : MvPolynomial (Fin 2) ℤ
  a00 : MvPolynomial (Fin 2) ℤ

namespace MvQuadOp

noncomputable section

abbrev dx (f : MvPolynomial (Fin 2) ℤ) := mvDeriv 0 f
abbrev dq (f : MvPolynomial (Fin 2) ℤ) := mvDeriv 1 f
abbrev dxx (f : MvPolynomial (Fin 2) ℤ) := mvDeriv 0 (mvDeriv 0 f)
abbrev dxq (f : MvPolynomial (Fin 2) ℤ) := mvDeriv 0 (mvDeriv 1 f)
abbrev dqq (f : MvPolynomial (Fin 2) ℤ) := mvDeriv 1 (mvDeriv 1 f)

/-- PBW normal-ordered element of `WeylA2Param ℤ ħ` represented by an `MvQuadOp`. -/
def toWeyl (ħ : ℤ) (A : MvQuadOp) : WeylA2Param ℤ ħ :=
  mvToWeyl ħ A.a20 * (WeylA2Param.P * WeylA2Param.P) +
  mvToWeyl ħ A.a11 * (WeylA2Param.P * WeylA2Param.Z) +
  mvToWeyl ħ A.a02 * (WeylA2Param.Z * WeylA2Param.Z) +
  mvToWeyl ħ A.a10 * WeylA2Param.P +
  mvToWeyl ħ A.a01 * WeylA2Param.Z +
  mvToWeyl ħ A.a00

-- The 15 normal-ordered PBW product slots of `A.toWeyl ħ * B.toWeyl ħ`:
def p40 (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := A.a20 * B.a20
def p31 (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := A.a20 * B.a11 + A.a11 * B.a20
def p22 (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := A.a20 * B.a02 + A.a11 * B.a11 + A.a02 * B.a20
def p13 (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := A.a11 * B.a02 + A.a02 * B.a11
def p04 (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := A.a02 * B.a02

def p30 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a20 * B.a10 + A.a10 * B.a20 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a20) + MvPolynomial.C ħ * (A.a11 * dq B.a20)

def p21 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a20 * B.a01 + A.a11 * B.a10 + A.a10 * B.a11 + A.a01 * B.a20 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a11) +
  MvPolynomial.C ħ * (A.a11 * dq B.a11 + A.a11 * dx B.a20) +
  MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a20)

def p12 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a11 * B.a01 + A.a02 * B.a10 + A.a10 * B.a02 + A.a01 * B.a11 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a02) +
  MvPolynomial.C ħ * (A.a11 * dq B.a02 + A.a11 * dx B.a11) +
  MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a11)

def p03 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a02 * B.a01 + A.a01 * B.a02 +
  MvPolynomial.C ħ * (A.a11 * dx B.a02) + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a02)

def p20 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a20 * B.a00 + A.a10 * B.a10 + A.a00 * B.a20 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a10) +
  MvPolynomial.C ħ * (A.a11 * dq B.a10 + A.a10 * dx B.a20 + A.a01 * dq B.a20) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a20 + A.a11 * dxq B.a20 + A.a02 * dqq B.a20)

def p11 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a11 * B.a00 + A.a10 * B.a01 + A.a01 * B.a10 + A.a00 * B.a11 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a01 + A.a02 * dq B.a10) +
  MvPolynomial.C ħ * (A.a11 * dq B.a01 + A.a11 * dx B.a10 + A.a10 * dx B.a11 + A.a01 * dq B.a11) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a11 + A.a11 * dxq B.a11 + A.a02 * dqq B.a11)

def p02 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a02 * B.a00 + A.a01 * B.a01 + A.a00 * B.a02 +
  MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a01) +
  MvPolynomial.C ħ * (A.a11 * dx B.a01 + A.a10 * dx B.a02 + A.a01 * dq B.a02) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a02 + A.a11 * dxq B.a02 + A.a02 * dqq B.a02)

def p10 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a10 * B.a00 + A.a00 * B.a10 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a00) +
  MvPolynomial.C ħ * (A.a11 * dq B.a00 + A.a10 * dx B.a10 + A.a01 * dq B.a10) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a10 + A.a11 * dxq B.a10 + A.a02 * dqq B.a10)

def p01 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a01 * B.a00 + A.a00 * B.a01 +
  MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a00) +
  MvPolynomial.C ħ * (A.a11 * dx B.a00 + A.a10 * dx B.a01 + A.a01 * dq B.a01) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a01 + A.a11 * dxq B.a01 + A.a02 * dqq B.a01)

def p00 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a00 * B.a00 +
  MvPolynomial.C ħ * (A.a10 * dx B.a00 + A.a01 * dq B.a00) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a00 + A.a11 * dxq B.a00 + A.a02 * dqq B.a00)

-- Commutator monomials `P^c * Z^d` abbreviations for clean reassociation
abbrev mP (ħ : ℤ) : WeylA2Param ℤ ħ := WeylA2Param.P
abbrev mZ (ħ : ℤ) : WeylA2Param ℤ ħ := WeylA2Param.Z

private lemma comm_PZ (ħ : ℤ) : mP ħ * mZ ħ = mZ ħ * mP ħ := WeylA2Param.comm_P_Z

-- Helper: pull scalar algebraMap ℤ _ c past mvToWeyl ħ a
private lemma mv_mul_alg (ħ c : ℤ) (a b : MvPolynomial (Fin 2) ℤ) :
    mvToWeyl ħ a * algebraMap ℤ (WeylA2Param ℤ ħ) c * mvToWeyl ħ b =
    mvToWeyl ħ (MvPolynomial.C c * (a * b)) := by
  rw [← Algebra.commutes c (mvToWeyl ħ a), mul_assoc, ← map_mul, ← mvToWeyl_C, ← map_mul]

private lemma mv_mul_mv (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) :
    mvToWeyl ħ a * mvToWeyl ħ b = mvToWeyl ħ (a * b) := (map_mul _ _ _).symm

-- Normalize each of the 6 left basis monomials times a single right term `mvToWeyl ħ b * M`:
private lemma norm_P2_term (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) (M : WeylA2Param ℤ ħ) :
    (mvToWeyl ħ a * (mP ħ * mP ħ)) * (mvToWeyl ħ b * M) =
    mvToWeyl ħ (a * b) * (mP ħ * mP ħ * M) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dx b)) * (mP ħ * M) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxx b)) * M := by
  have h := P2_mul_mvToWeyl ħ b
  calc (mvToWeyl ħ a * (mP ħ * mP ħ)) * (mvToWeyl ħ b * M)
      = mvToWeyl ħ a * ((mP ħ * mP ħ) * mvToWeyl ħ b) * M := by simp only [mul_assoc]
    _ = mvToWeyl ħ a * (mvToWeyl ħ b * (mP ħ * mP ħ) +
          algebraMap ℤ _ (2 * ħ) * mvToWeyl ħ (dx b) * mP ħ +
          algebraMap ℤ _ (ħ * ħ) * mvToWeyl ħ (dxx b)) * M := by rw [h]
    _ = _ := by
          simp only [mul_add, add_mul]
          congr 1; congr 1
          · simp only [← mul_assoc, mv_mul_mv]
          · simp only [← mul_assoc, mv_mul_alg]
          · simp only [← mul_assoc, mv_mul_alg]

private lemma norm_PZ_term (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) (M : WeylA2Param ℤ ħ) :
    (mvToWeyl ħ a * (mP ħ * mZ ħ)) * (mvToWeyl ħ b * M) =
    mvToWeyl ħ (a * b) * (mP ħ * mZ ħ * M) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx b)) * (mZ ħ * M) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq b)) * (mP ħ * M) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxq b)) * M := by
  have h := PZ_mul_mvToWeyl ħ b
  calc (mvToWeyl ħ a * (mP ħ * mZ ħ)) * (mvToWeyl ħ b * M)
      = mvToWeyl ħ a * ((mP ħ * mZ ħ) * mvToWeyl ħ b) * M := by simp only [mul_assoc]
    _ = mvToWeyl ħ a * (mvToWeyl ħ b * (mP ħ * mZ ħ) +
          algebraMap ℤ _ ħ * mvToWeyl ħ (dx b) * mZ ħ +
          algebraMap ℤ _ ħ * mvToWeyl ħ (dq b) * mP ħ +
          algebraMap ℤ _ (ħ * ħ) * mvToWeyl ħ (dxq b)) * M := by rw [h]
    _ = _ := by
          simp only [mul_add, add_mul]
          congr 1; congr 1; congr 1
          · simp only [← mul_assoc, mv_mul_mv]
          · simp only [← mul_assoc, mv_mul_alg]
          · simp only [← mul_assoc, mv_mul_alg]
          · simp only [← mul_assoc, mv_mul_alg]

private lemma norm_Z2_term (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) (M : WeylA2Param ℤ ħ) :
    (mvToWeyl ħ a * (mZ ħ * mZ ħ)) * (mvToWeyl ħ b * M) =
    mvToWeyl ħ (a * b) * (mZ ħ * mZ ħ * M) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dq b)) * (mZ ħ * M) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dqq b)) * M := by
  have h := Z2_mul_mvToWeyl ħ b
  calc (mvToWeyl ħ a * (mZ ħ * mZ ħ)) * (mvToWeyl ħ b * M)
      = mvToWeyl ħ a * ((mZ ħ * mZ ħ) * mvToWeyl ħ b) * M := by simp only [mul_assoc]
    _ = mvToWeyl ħ a * (mvToWeyl ħ b * (mZ ħ * mZ ħ) +
          algebraMap ℤ _ (2 * ħ) * mvToWeyl ħ (dq b) * mZ ħ +
          algebraMap ℤ _ (ħ * ħ) * mvToWeyl ħ (dqq b)) * M := by rw [h]
    _ = _ := by
          simp only [mul_add, add_mul]
          congr 1; congr 1
          · simp only [← mul_assoc, mv_mul_mv]
          · simp only [← mul_assoc, mv_mul_alg]
          · simp only [← mul_assoc, mv_mul_alg]

private lemma norm_P_term (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) (M : WeylA2Param ℤ ħ) :
    (mvToWeyl ħ a * mP ħ) * (mvToWeyl ħ b * M) =
    mvToWeyl ħ (a * b) * (mP ħ * M) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx b)) * M := by
  have h := P_mul_mvToWeyl ħ b
  calc (mvToWeyl ħ a * mP ħ) * (mvToWeyl ħ b * M)
      = mvToWeyl ħ a * (mP ħ * mvToWeyl ħ b) * M := by simp only [mul_assoc]
    _ = mvToWeyl ħ a * (mvToWeyl ħ b * mP ħ +
          algebraMap ℤ _ ħ * mvToWeyl ħ (dx b)) * M := by rw [h]
    _ = _ := by
          simp only [mul_add, add_mul]
          congr 1
          · simp only [← mul_assoc, mv_mul_mv]
          · simp only [← mul_assoc, mv_mul_alg]

private lemma norm_Z_term (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) (M : WeylA2Param ℤ ħ) :
    (mvToWeyl ħ a * mZ ħ) * (mvToWeyl ħ b * M) =
    mvToWeyl ħ (a * b) * (mZ ħ * M) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq b)) * M := by
  have h := Z_mul_mvToWeyl ħ b
  calc (mvToWeyl ħ a * mZ ħ) * (mvToWeyl ħ b * M)
      = mvToWeyl ħ a * (mZ ħ * mvToWeyl ħ b) * M := by simp only [mul_assoc]
    _ = mvToWeyl ħ a * (mvToWeyl ħ b * mZ ħ +
          algebraMap ℤ _ ħ * mvToWeyl ħ (dq b)) * M := by rw [h]
    _ = _ := by
          simp only [mul_add, add_mul]
          congr 1
          · simp only [← mul_assoc, mv_mul_mv]
          · simp only [← mul_assoc, mv_mul_alg]

-- Canonical `P^c * Z^d` monomial abbreviations up to degree 4
private lemma pz_norm_1 (ħ : ℤ) : mZ ħ * (mP ħ * mP ħ) = mP ħ * mP ħ * mZ ħ := by
  calc mZ ħ * (mP ħ * mP ħ) = (mZ ħ * mP ħ) * mP ħ := (mul_assoc _ _ _).symm
    _ = (mP ħ * mZ ħ) * mP ħ := by rw [comm_PZ]
    _ = mP ħ * (mZ ħ * mP ħ) := mul_assoc _ _ _
    _ = mP ħ * (mP ħ * mZ ħ) := by rw [comm_PZ]
    _ = mP ħ * mP ħ * mZ ħ := (mul_assoc _ _ _).symm

private lemma pz_norm_2 (ħ : ℤ) : mZ ħ * (mP ħ * mZ ħ) = mP ħ * (mZ ħ * mZ ħ) := by
  calc mZ ħ * (mP ħ * mZ ħ) = (mZ ħ * mP ħ) * mZ ħ := (mul_assoc _ _ _).symm
    _ = (mP ħ * mZ ħ) * mZ ħ := by rw [comm_PZ]
    _ = mP ħ * (mZ ħ * mZ ħ) := mul_assoc _ _ _

private lemma pz_norm_3 (ħ : ℤ) : (mP ħ * mZ ħ) * (mP ħ * mP ħ) = mP ħ * mP ħ * mP ħ * mZ ħ := by
  calc (mP ħ * mZ ħ) * (mP ħ * mP ħ) = mP ħ * (mZ ħ * (mP ħ * mP ħ)) := mul_assoc _ _ _
    _ = mP ħ * (mP ħ * mP ħ * mZ ħ) := by rw [pz_norm_1]
    _ = mP ħ * mP ħ * mP ħ * mZ ħ := by simp only [mul_assoc]

private lemma pz_norm_4 (ħ : ℤ) : (mP ħ * mZ ħ) * (mP ħ * mZ ħ) = mP ħ * mP ħ * (mZ ħ * mZ ħ) := by
  calc (mP ħ * mZ ħ) * (mP ħ * mZ ħ) = mP ħ * (mZ ħ * (mP ħ * mZ ħ)) := mul_assoc _ _ _
    _ = mP ħ * (mP ħ * (mZ ħ * mZ ħ)) := by rw [pz_norm_2]
    _ = mP ħ * mP ħ * (mZ ħ * mZ ħ) := (mul_assoc _ _ _).symm

private lemma pz_norm_5 (ħ : ℤ) : (mZ ħ * mZ ħ) * (mP ħ * mP ħ) = mP ħ * mP ħ * (mZ ħ * mZ ħ) := by
  calc (mZ ħ * mZ ħ) * (mP ħ * mP ħ) = mZ ħ * (mZ ħ * (mP ħ * mP ħ)) := mul_assoc _ _ _
    _ = mZ ħ * (mP ħ * mP ħ * mZ ħ) := by rw [pz_norm_1]
    _ = (mZ ħ * (mP ħ * mP ħ)) * mZ ħ := (mul_assoc _ _ _).symm
    _ = (mP ħ * mP ħ * mZ ħ) * mZ ħ := by rw [pz_norm_1]
    _ = mP ħ * mP ħ * (mZ ħ * mZ ħ) := mul_assoc _ _ _

private lemma pz_norm_6 (ħ : ℤ) : (mZ ħ * mZ ħ) * (mP ħ * mZ ħ) = mP ħ * (mZ ħ * mZ ħ * mZ ħ) := by
  calc (mZ ħ * mZ ħ) * (mP ħ * mZ ħ) = mZ ħ * (mZ ħ * (mP ħ * mZ ħ)) := mul_assoc _ _ _
    _ = mZ ħ * (mP ħ * (mZ ħ * mZ ħ)) := by rw [pz_norm_2]
    _ = (mZ ħ * mP ħ) * (mZ ħ * mZ ħ) := (mul_assoc _ _ _).symm
    _ = (mP ħ * mZ ħ) * (mZ ħ * mZ ħ) := by rw [comm_PZ]
    _ = mP ħ * (mZ ħ * mZ ħ * mZ ħ) := by simp only [mul_assoc]

private lemma pz_norm_7 (ħ : ℤ) : (mP ħ * mZ ħ) * mP ħ = mP ħ * mP ħ * mZ ħ := by
  calc (mP ħ * mZ ħ) * mP ħ = mP ħ * (mZ ħ * mP ħ) := mul_assoc _ _ _
    _ = mP ħ * (mP ħ * mZ ħ) := by rw [comm_PZ]
    _ = mP ħ * mP ħ * mZ ħ := (mul_assoc _ _ _).symm

private lemma pz_norm_8 (ħ : ℤ) : (mZ ħ * mZ ħ) * mP ħ = mP ħ * (mZ ħ * mZ ħ) := by
  calc (mZ ħ * mZ ħ) * mP ħ = mZ ħ * (mZ ħ * mP ħ) := mul_assoc _ _ _
    _ = mZ ħ * (mP ħ * mZ ħ) := by rw [comm_PZ]
    _ = mP ħ * (mZ ħ * mZ ħ) := pz_norm_2 ħ

-- Clean 15-slot collector so `toWeyl_mul` splits by row and stays far under 200k heartbeats
private lemma sum15_add (ħ : ℤ)
    (M40 M31 M22 M13 M04 M30 M21 M12 M03 M20 M11 M02 M10 M01 : WeylA2Param ℤ ħ)
    (a40 a31 a22 a13 a04 a30 a21 a12 a03 a20 a11 a02 a10 a01 a00
     b40 b31 b22 b13 b04 b30 b21 b12 b03 b20 b11 b02 b10 b01 b00 : MvPolynomial (Fin 2) ℤ) :
    (mvToWeyl ħ a40 * M40 + mvToWeyl ħ a31 * M31 + mvToWeyl ħ a22 * M22 +
     mvToWeyl ħ a13 * M13 + mvToWeyl ħ a04 * M04 + mvToWeyl ħ a30 * M30 +
     mvToWeyl ħ a21 * M21 + mvToWeyl ħ a12 * M12 + mvToWeyl ħ a03 * M03 +
     mvToWeyl ħ a20 * M20 + mvToWeyl ħ a11 * M11 + mvToWeyl ħ a02 * M02 +
     mvToWeyl ħ a10 * M10 + mvToWeyl ħ a01 * M01 + mvToWeyl ħ a00) +
    (mvToWeyl ħ b40 * M40 + mvToWeyl ħ b31 * M31 + mvToWeyl ħ b22 * M22 +
     mvToWeyl ħ b13 * M13 + mvToWeyl ħ b04 * M04 + mvToWeyl ħ b30 * M30 +
     mvToWeyl ħ b21 * M21 + mvToWeyl ħ b12 * M12 + mvToWeyl ħ b03 * M03 +
     mvToWeyl ħ b20 * M20 + mvToWeyl ħ b11 * M11 + mvToWeyl ħ b02 * M02 +
     mvToWeyl ħ b10 * M10 + mvToWeyl ħ b01 * M01 + mvToWeyl ħ b00) =
    mvToWeyl ħ (a40 + b40) * M40 + mvToWeyl ħ (a31 + b31) * M31 + mvToWeyl ħ (a22 + b22) * M22 +
    mvToWeyl ħ (a13 + b13) * M13 + mvToWeyl ħ (a04 + b04) * M04 + mvToWeyl ħ (a30 + b30) * M30 +
    mvToWeyl ħ (a21 + b21) * M21 + mvToWeyl ħ (a12 + b12) * M12 + mvToWeyl ħ (a03 + b03) * M03 +
    mvToWeyl ħ (a20 + b20) * M20 + mvToWeyl ħ (a11 + b11) * M11 + mvToWeyl ħ (a02 + b02) * M02 +
    mvToWeyl ħ (a10 + b10) * M10 + mvToWeyl ħ (a01 + b01) * M01 + mvToWeyl ħ (a00 + b00) := by
  simp only [map_add, add_mul]
  set x40 := mvToWeyl ħ a40 * M40; set y40 := mvToWeyl ħ b40 * M40
  set x31 := mvToWeyl ħ a31 * M31; set y31 := mvToWeyl ħ b31 * M31
  set x22 := mvToWeyl ħ a22 * M22; set y22 := mvToWeyl ħ b22 * M22
  set x13 := mvToWeyl ħ a13 * M13; set y13 := mvToWeyl ħ b13 * M13
  set x04 := mvToWeyl ħ a04 * M04; set y04 := mvToWeyl ħ b04 * M04
  set x30 := mvToWeyl ħ a30 * M30; set y30 := mvToWeyl ħ b30 * M30
  set x21 := mvToWeyl ħ a21 * M21; set y21 := mvToWeyl ħ b21 * M21
  set x12 := mvToWeyl ħ a12 * M12; set y12 := mvToWeyl ħ b12 * M12
  set x03 := mvToWeyl ħ a03 * M03; set y03 := mvToWeyl ħ b03 * M03
  set x20 := mvToWeyl ħ a20 * M20; set y20 := mvToWeyl ħ b20 * M20
  set x11 := mvToWeyl ħ a11 * M11; set y11 := mvToWeyl ħ b11 * M11
  set x02 := mvToWeyl ħ a02 * M02; set y02 := mvToWeyl ħ b02 * M02
  set x10 := mvToWeyl ħ a10 * M10; set y10 := mvToWeyl ħ b10 * M10
  set x01 := mvToWeyl ħ a01 * M01; set y01 := mvToWeyl ħ b01 * M01
  set x00 := mvToWeyl ħ a00; set y00 := mvToWeyl ħ b00
  abel

private lemma toWeyl_mul_row20 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    (mvToWeyl ħ a * (mP ħ * mP ħ)) * B.toWeyl ħ =
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a02) * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a10 + MvPolynomial.C (2 * ħ) * (a * dx B.a20)) * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a01 + MvPolynomial.C (2 * ħ) * (a * dx B.a11)) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dx B.a02)) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a00 + MvPolynomial.C (2 * ħ) * (a * dx B.a10) +
      MvPolynomial.C (ħ * ħ) * (a * dxx B.a20)) * (mP ħ * mP ħ) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dx B.a01) +
      MvPolynomial.C (ħ * ħ) * (a * dxx B.a11)) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxx B.a02)) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dx B.a00) +
      MvPolynomial.C (ħ * ħ) * (a * dxx B.a10)) * mP ħ +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxx B.a01)) * mZ ħ +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxx B.a00)) := by
  unfold toWeyl
  simp only [mul_add]
  have h00 := norm_P2_term ħ a B.a00 1; simp only [mul_one] at h00
  rw [norm_P2_term, norm_P2_term, norm_P2_term, norm_P2_term, norm_P2_term, h00]
  have hP2_PZ : mP ħ * mP ħ * (mP ħ * mZ ħ) = mP ħ * mP ħ * mP ħ * mZ ħ := by simp only [mul_assoc]
  have hP_P2 : mP ħ * (mP ħ * mP ħ) = mP ħ * mP ħ * mP ħ := by simp only [mul_assoc]
  have hP_PZ : mP ħ * (mP ħ * mZ ħ) = mP ħ * mP ħ * mZ ħ := by simp only [mul_assoc]
  simp only [hP2_PZ, hP_P2, hP_PZ, map_zero, zero_mul, add_zero, map_add, add_mul]
  abel

private lemma toWeyl_mul_row11 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    (mvToWeyl ħ a * (mP ħ * mZ ħ)) * B.toWeyl ħ =
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a02) * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a20)) * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a10 + MvPolynomial.C ħ * (a * dx B.a20) +
      MvPolynomial.C ħ * (a * dq B.a11)) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a01 + MvPolynomial.C ħ * (a * dx B.a11) +
      MvPolynomial.C ħ * (a * dq B.a02)) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a02)) * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a10) +
      MvPolynomial.C (ħ * ħ) * (a * dxq B.a20)) * (mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a00 + MvPolynomial.C ħ * (a * dx B.a10) + MvPolynomial.C ħ * (a * dq B.a01) +
      MvPolynomial.C (ħ * ħ) * (a * dxq B.a11)) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a01) +
      MvPolynomial.C (ħ * ħ) * (a * dxq B.a02)) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a00) +
      MvPolynomial.C (ħ * ħ) * (a * dxq B.a10)) * mP ħ +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a00) +
      MvPolynomial.C (ħ * ħ) * (a * dxq B.a01)) * mZ ħ +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxq B.a00)) := by
  unfold toWeyl
  simp only [mul_add]
  have h00 := norm_PZ_term ħ a B.a00 1; simp only [mul_one] at h00
  rw [norm_PZ_term, norm_PZ_term, norm_PZ_term, norm_PZ_term, norm_PZ_term, h00]
  have hP_P2 : mP ħ * (mP ħ * mP ħ) = mP ħ * mP ħ * mP ħ := by simp only [mul_assoc]
  have hP_PZ : mP ħ * (mP ħ * mZ ħ) = mP ħ * mP ħ * mZ ħ := by simp only [mul_assoc]
  have hZ_Z2 : mZ ħ * (mZ ħ * mZ ħ) = mZ ħ * mZ ħ * mZ ħ := by simp only [mul_assoc]
  have hPZ_Z2 : (mP ħ * mZ ħ) * (mZ ħ * mZ ħ) = mP ħ * (mZ ħ * mZ ħ * mZ ħ) := by simp only [mul_assoc]
  have hPZ_Z : (mP ħ * mZ ħ) * mZ ħ = mP ħ * (mZ ħ * mZ ħ) := by simp only [mul_assoc]
  have hZ_P : mZ ħ * mP ħ = mP ħ * mZ ħ := (comm_PZ ħ).symm
  simp only [hP_P2, hP_PZ, hZ_Z2, hPZ_Z2, hPZ_Z, hZ_P,
             pz_norm_1, pz_norm_2, pz_norm_3, pz_norm_4, pz_norm_7,
             map_zero, zero_mul, zero_add, add_zero, map_add, add_mul]
  abel

private lemma toWeyl_mul_row02 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    (mvToWeyl ħ a * (mZ ħ * mZ ħ)) * B.toWeyl ħ =
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a02) * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dq B.a20)) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a10 + MvPolynomial.C (2 * ħ) * (a * dq B.a11)) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a01 + MvPolynomial.C (2 * ħ) * (a * dq B.a02)) * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dqq B.a20)) * (mP ħ * mP ħ) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dq B.a10) +
      MvPolynomial.C (ħ * ħ) * (a * dqq B.a11)) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a00 + MvPolynomial.C (2 * ħ) * (a * dq B.a01) +
      MvPolynomial.C (ħ * ħ) * (a * dqq B.a02)) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dqq B.a10)) * mP ħ +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dq B.a00) +
      MvPolynomial.C (ħ * ħ) * (a * dqq B.a01)) * mZ ħ +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dqq B.a00)) := by
  unfold toWeyl
  simp only [mul_add]
  have h00 := norm_Z2_term ħ a B.a00 1; simp only [mul_one] at h00
  rw [norm_Z2_term, norm_Z2_term, norm_Z2_term, norm_Z2_term, norm_Z2_term, h00]
  have hZ_Z2 : mZ ħ * (mZ ħ * mZ ħ) = mZ ħ * mZ ħ * mZ ħ := by simp only [mul_assoc]
  have hZ_P : mZ ħ * mP ħ = mP ħ * mZ ħ := (comm_PZ ħ).symm
  simp only [hZ_Z2, hZ_P, pz_norm_1, pz_norm_2, pz_norm_5, pz_norm_6, pz_norm_8,
             map_zero, zero_mul, zero_add, add_zero, map_add, add_mul]
  abel

private lemma toWeyl_mul_row10 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    (mvToWeyl ħ a * mP ħ) * B.toWeyl ħ =
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a02) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a10 + MvPolynomial.C ħ * (a * dx B.a20)) * (mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a01 + MvPolynomial.C ħ * (a * dx B.a11)) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a02)) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a00 + MvPolynomial.C ħ * (a * dx B.a10)) * mP ħ +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a01)) * mZ ħ +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a00)) := by
  unfold toWeyl
  simp only [mul_add]
  have h00 := norm_P_term ħ a B.a00 1; simp only [mul_one] at h00
  rw [norm_P_term, norm_P_term, norm_P_term, norm_P_term, norm_P_term, h00]
  have hP_P2 : mP ħ * (mP ħ * mP ħ) = mP ħ * mP ħ * mP ħ := by simp only [mul_assoc]
  have hP_PZ : mP ħ * (mP ħ * mZ ħ) = mP ħ * mP ħ * mZ ħ := by simp only [mul_assoc]
  simp only [hP_P2, hP_PZ, map_zero, zero_mul, zero_add, add_zero, map_add, add_mul]
  abel

private lemma toWeyl_mul_row01 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    (mvToWeyl ħ a * mZ ħ) * B.toWeyl ħ =
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a02) * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a20)) * (mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a10 + MvPolynomial.C ħ * (a * dq B.a11)) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a01 + MvPolynomial.C ħ * (a * dq B.a02)) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a10)) * mP ħ +
    mvToWeyl ħ (a * B.a00 + MvPolynomial.C ħ * (a * dq B.a01)) * mZ ħ +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a00)) := by
  unfold toWeyl
  simp only [mul_add]
  have h00 := norm_Z_term ħ a B.a00 1; simp only [mul_one] at h00
  rw [norm_Z_term, norm_Z_term, norm_Z_term, norm_Z_term, norm_Z_term, h00]
  have hZ_Z2 : mZ ħ * (mZ ħ * mZ ħ) = mZ ħ * mZ ħ * mZ ħ := by simp only [mul_assoc]
  have hZ_P : mZ ħ * mP ħ = mP ħ * mZ ħ := (comm_PZ ħ).symm
  simp only [hZ_Z2, hZ_P, pz_norm_1, pz_norm_2, map_zero, zero_mul, zero_add, add_zero, map_add, add_mul]
  abel

private lemma toWeyl_mul_row00 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    mvToWeyl ħ a * B.toWeyl ħ =
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ 0 * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a02) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a10) * mP ħ +
    mvToWeyl ħ (a * B.a01) * mZ ħ +
    mvToWeyl ħ (a * B.a00) := by
  unfold toWeyl
  simp only [mul_add, ← mul_assoc, mv_mul_mv, map_zero, zero_mul, zero_add]

/-- Exact 15-slot PBW normal-ordered expansion of `A.toWeyl ħ * B.toWeyl ħ`. -/
theorem toWeyl_mul (ħ : ℤ) (A B : MvQuadOp) :
    A.toWeyl ħ * B.toWeyl ħ =
    mvToWeyl ħ (p40 A B) * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ (p31 A B) * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (p22 A B) * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (p13 A B) * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ (p04 A B) * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (p30 ħ A B) * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (p21 ħ A B) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (p12 ħ A B) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (p03 ħ A B) * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (p20 ħ A B) * (mP ħ * mP ħ) +
    mvToWeyl ħ (p11 ħ A B) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (p02 ħ A B) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (p10 ħ A B) * mP ħ +
    mvToWeyl ħ (p01 ħ A B) * mZ ħ +
    mvToWeyl ħ (p00 ħ A B) := by
  change (mvToWeyl ħ A.a20 * (mP ħ * mP ħ) + mvToWeyl ħ A.a11 * (mP ħ * mZ ħ) +
    mvToWeyl ħ A.a02 * (mZ ħ * mZ ħ) + mvToWeyl ħ A.a10 * mP ħ +
    mvToWeyl ħ A.a01 * mZ ħ + mvToWeyl ħ A.a00) * B.toWeyl ħ = _
  simp only [add_mul]
  rw [toWeyl_mul_row20, toWeyl_mul_row11, toWeyl_mul_row02,
      toWeyl_mul_row10, toWeyl_mul_row01, toWeyl_mul_row00]
  rw [sum15_add, sum15_add, sum15_add, sum15_add, sum15_add]
  have eq40 : A.a20 * B.a20 + 0 + 0 + 0 + 0 + 0 = p40 A B := by unfold p40; ring
  have eq31 : A.a20 * B.a11 + A.a11 * B.a20 + 0 + 0 + 0 + 0 = p31 A B := by unfold p31; ring
  have eq22 : A.a20 * B.a02 + A.a11 * B.a11 + A.a02 * B.a20 + 0 + 0 + 0 = p22 A B := by unfold p22; ring
  have eq13 : 0 + A.a11 * B.a02 + A.a02 * B.a11 + 0 + 0 + 0 = p13 A B := by unfold p13; ring
  have eq04 : 0 + 0 + A.a02 * B.a02 + 0 + 0 + 0 = p04 A B := by unfold p04; ring
  have eq30 : (A.a20 * B.a10 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a20)) +
      MvPolynomial.C ħ * (A.a11 * dq B.a20) + 0 + A.a10 * B.a20 + 0 + 0 = p30 ħ A B := by
    unfold p30; ring
  have eq21 : (A.a20 * B.a01 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a11)) +
      (A.a11 * B.a10 + MvPolynomial.C ħ * (A.a11 * dx B.a20) + MvPolynomial.C ħ * (A.a11 * dq B.a11)) +
      MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a20) + A.a10 * B.a11 + A.a01 * B.a20 + 0 = p21 ħ A B := by
    unfold p21; ring
  have eq12 : MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a02) +
      (A.a11 * B.a01 + MvPolynomial.C ħ * (A.a11 * dx B.a11) + MvPolynomial.C ħ * (A.a11 * dq B.a02)) +
      (A.a02 * B.a10 + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a11)) +
      A.a10 * B.a02 + A.a01 * B.a11 + 0 = p12 ħ A B := by
    unfold p12; ring
  have eq03 : 0 + MvPolynomial.C ħ * (A.a11 * dx B.a02) +
      (A.a02 * B.a01 + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a02)) + 0 + A.a01 * B.a02 + 0 = p03 ħ A B := by
    unfold p03; ring
  have eq20 : (A.a20 * B.a00 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a10) +
        MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a20)) +
      (MvPolynomial.C ħ * (A.a11 * dq B.a10) + MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a20)) +
      MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a20) +
      (A.a10 * B.a10 + MvPolynomial.C ħ * (A.a10 * dx B.a20)) +
      MvPolynomial.C ħ * (A.a01 * dq B.a20) + A.a00 * B.a20 = p20 ħ A B := by
    unfold p20; ring
  have eq11 : (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a01) +
        MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a11)) +
      (A.a11 * B.a00 + MvPolynomial.C ħ * (A.a11 * dx B.a10) + MvPolynomial.C ħ * (A.a11 * dq B.a01) +
        MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a11)) +
      (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a10) + MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a11)) +
      (A.a10 * B.a01 + MvPolynomial.C ħ * (A.a10 * dx B.a11)) +
      (A.a01 * B.a10 + MvPolynomial.C ħ * (A.a01 * dq B.a11)) + A.a00 * B.a11 = p11 ħ A B := by
    unfold p11; ring
  have eq02 : MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a02) +
      (MvPolynomial.C ħ * (A.a11 * dx B.a01) + MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a02)) +
      (A.a02 * B.a00 + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a01) +
        MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a02)) +
      MvPolynomial.C ħ * (A.a10 * dx B.a02) +
      (A.a01 * B.a01 + MvPolynomial.C ħ * (A.a01 * dq B.a02)) + A.a00 * B.a02 = p02 ħ A B := by
    unfold p02; ring
  have eq10 : (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a00) +
        MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a10)) +
      (MvPolynomial.C ħ * (A.a11 * dq B.a00) + MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a10)) +
      MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a10) +
      (A.a10 * B.a00 + MvPolynomial.C ħ * (A.a10 * dx B.a10)) +
      MvPolynomial.C ħ * (A.a01 * dq B.a10) + A.a00 * B.a10 = p10 ħ A B := by
    unfold p10; ring
  have eq01 : MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a01) +
      (MvPolynomial.C ħ * (A.a11 * dx B.a00) + MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a01)) +
      (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a00) + MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a01)) +
      MvPolynomial.C ħ * (A.a10 * dx B.a01) +
      (A.a01 * B.a00 + MvPolynomial.C ħ * (A.a01 * dq B.a01)) + A.a00 * B.a01 = p01 ħ A B := by
    unfold p01; ring
  have eq00 : MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a00) +
      MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a00) +
      MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a00) +
      MvPolynomial.C ħ * (A.a10 * dx B.a00) +
      MvPolynomial.C ħ * (A.a01 * dq B.a00) + A.a00 * B.a00 = p00 ħ A B := by
    unfold p00; ring
  rw [eq40, eq31, eq22, eq13, eq04, eq30, eq21, eq12, eq03, eq20, eq11, eq02, eq10, eq01, eq00]

-- The 10 commutator slots of `[A, B] - target` (`deg 4` slots cancel identically!)
def c30 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p30 ħ A B - p30 ħ B A
def c21 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p21 ħ A B - p21 ħ B A
def c12 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p12 ħ A B - p12 ħ B A
def c03 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p03 ħ A B - p03 ħ B A
def c20 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p20 ħ A B - p20 ħ B A
def c11 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p11 ħ A B - p11 ħ B A
def c02 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p02 ħ A B - p02 ħ B A
def c10 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p10 ħ A B - p10 ħ B A
def c01 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p01 ħ A B - p01 ħ B A
def c00 (ħ : ℤ) (A B : MvQuadOp) (target : ℤ) : MvPolynomial (Fin 2) ℤ :=
  p00 ħ A B - p00 ħ B A - MvPolynomial.C target

theorem comm_eq_of_slots_zero (ħ : ℤ) (A B : MvQuadOp) (target : ℤ)
    (h30 : c30 ħ A B = 0) (h21 : c21 ħ A B = 0) (h12 : c12 ħ A B = 0) (h03 : c03 ħ A B = 0)
    (h20 : c20 ħ A B = 0) (h11 : c11 ħ A B = 0) (h02 : c02 ħ A B = 0)
    (h10 : c10 ħ A B = 0) (h01 : c01 ħ A B = 0) (h00 : c00 ħ A B target = 0) :
    A.toWeyl ħ * B.toWeyl ħ - B.toWeyl ħ * A.toWeyl ħ = algebraMap ℤ _ target := by
  have hp40 : p40 A B = p40 B A := by unfold p40; ring
  have hp31 : p31 A B = p31 B A := by unfold p31; ring
  have hp22 : p22 A B = p22 B A := by unfold p22; ring
  have hp13 : p13 A B = p13 B A := by unfold p13; ring
  have hp04 : p04 A B = p04 B A := by unfold p04; ring
  have hp30 : p30 ħ A B = p30 ħ B A := sub_eq_zero.mp h30
  have hp21 : p21 ħ A B = p21 ħ B A := sub_eq_zero.mp h21
  have hp12 : p12 ħ A B = p12 ħ B A := sub_eq_zero.mp h12
  have hp03 : p03 ħ A B = p03 ħ B A := sub_eq_zero.mp h03
  have hp20 : p20 ħ A B = p20 ħ B A := sub_eq_zero.mp h20
  have hp11 : p11 ħ A B = p11 ħ B A := sub_eq_zero.mp h11
  have hp02 : p02 ħ A B = p02 ħ B A := sub_eq_zero.mp h02
  have hp10 : p10 ħ A B = p10 ħ B A := sub_eq_zero.mp h10
  have hp01 : p01 ħ A B = p01 ħ B A := sub_eq_zero.mp h01
  have hp00 : p00 ħ A B = p00 ħ B A + MvPolynomial.C target := by
    unfold c00 at h00
    rw [sub_eq_zero] at h00
    exact (eq_add_of_sub_eq h00).trans (add_comm _ _)
  rw [toWeyl_mul, toWeyl_mul, hp40, hp31, hp22, hp13, hp04,
      hp30, hp21, hp12, hp03, hp20, hp11, hp02, hp10, hp01, hp00, map_add, mvToWeyl_C]
  abel

/-! #### Uniform `degQ` and `l1Norm` Bounds for `MvQuadOp` -/

/-- Uniform degree-`≤ 23` and `l1Norm ≤ B` predicate on all 6 slots and their 1st/2nd derivatives. -/
def Bounded (A : MvQuadOp) (B : ℕ) : Prop :=
  (∀ f ∈ ([A.a20, A.a11, A.a02, A.a10, A.a01, A.a00] : List (MvPolynomial (Fin 2) ℤ)),
    (∀ m ∈ f.support, m 1 ≤ 23) ∧
    l1Norm f ≤ B ∧ l1Norm (dx f) ≤ B ∧ l1Norm (dq f) ≤ B ∧
    l1Norm (dxx f) ≤ B ∧ l1Norm (dxq f) ≤ B ∧ l1Norm (dqq f) ≤ B)

private lemma degQ_p_bound {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ f ∈ ([A.a20, A.a11, A.a02, A.a10, A.a01, A.a00] : List _),
    ∀ g ∈ ([B.a20, B.a11, B.a02, B.a10, B.a01, B.a00] : List _),
      (∀ m ∈ (f * g).support, m 1 ≤ KRON_DQ) ∧
      (∀ m ∈ (f * dx g).support, m 1 ≤ KRON_DQ) ∧
      (∀ m ∈ (f * dq g).support, m 1 ≤ KRON_DQ) ∧
      (∀ m ∈ (f * dxx g).support, m 1 ≤ KRON_DQ) ∧
      (∀ m ∈ (f * dxq g).support, m 1 ≤ KRON_DQ) ∧
      (∀ m ∈ (f * dqq g).support, m 1 ≤ KRON_DQ) := by
  intro f hf g hg
  have df := (hA f hf).1
  have dg := (hB g hg).1
  refine ⟨degQ_mul_le df dg, degQ_mul_le df (degQ_mvDeriv_le 0 dg),
          degQ_mul_le df (degQ_mvDeriv_le 1 dg),
          degQ_mul_le df (degQ_mvDeriv_le 0 (degQ_mvDeriv_le 0 dg)),
          degQ_mul_le df (degQ_mvDeriv_le 0 (degQ_mvDeriv_le 1 dg)),
          degQ_mul_le df (degQ_mvDeriv_le 1 (degQ_mvDeriv_le 1 dg))⟩

private lemma l1_pair_bound {f g : MvPolynomial (Fin 2) ℤ} {N : ℕ}
    (hf : l1Norm f ≤ N) (hg : l1Norm g ≤ N) : l1Norm (f * g) ≤ N * N :=
  (l1Norm_mul_le f g).trans (Nat.mul_le_mul hf hg)

private lemma l1_C_pair_bound {c : ℤ} {k : ℕ} (hc : c.natAbs ≤ k)
    {P : MvPolynomial (Fin 2) ℤ} {M : ℕ} (hP : l1Norm P ≤ M) :
    l1Norm (MvPolynomial.C c * P) ≤ k * M := by
  rw [l1Norm_C_mul]; exact Nat.mul_le_mul hc hP

-- Helper lemmas bounding every `p_ij` when `|ħ| ≤ 2` and `A.Bounded N, B.Bounded N`:
private lemma l1_p30_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p30 ħ A B) ≤ 8 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha10 := hA A.a10 (by simp)
  have hb20 := hB B.a20 (by simp); have hb10 := hB B.a10 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  unfold p30
  have t1 := l1_pair_bound ha20.2.1 hb10.2.1
  have t2 := l1_pair_bound ha10.2.1 hb20.2.1
  have t3 := l1_C_pair_bound h2ħ (l1_pair_bound ha20.2.1 hb20.2.2.1)
  have t4 := l1_C_pair_bound hħ (l1_pair_bound ha11.2.1 hb20.2.2.2.1)
  have := l1Norm_add_le (A.a20 * B.a10 + A.a10 * B.a20 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a20))
    (MvPolynomial.C ħ * (A.a11 * dq B.a20))
  have := l1Norm_add_le (A.a20 * B.a10 + A.a10 * B.a20) (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a20))
  have := l1Norm_add_le (A.a20 * B.a10) (A.a10 * B.a20)
  omega

private lemma l1_p21_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p21 ħ A B) ≤ 16 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp)
  have hb20 := hB B.a20 (by simp); have hb11 := hB B.a11 (by simp)
  have hb10 := hB B.a10 (by simp); have hb01 := hB B.a01 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  unfold p21
  have t1 := l1_pair_bound ha20.2.1 hb01.2.1
  have t2 := l1_pair_bound ha11.2.1 hb10.2.1
  have t3 := l1_pair_bound ha10.2.1 hb11.2.1
  have t4 := l1_pair_bound ha01.2.1 hb20.2.1
  have t5 := l1_C_pair_bound h2ħ (l1_pair_bound ha20.2.1 hb11.2.2.1)
  have t6a := l1_pair_bound ha11.2.1 hb11.2.2.2.1
  have t6b := l1_pair_bound ha11.2.1 hb20.2.2.1
  have t6 := l1_C_pair_bound hħ ((l1Norm_add_le _ _).trans (Nat.add_le_add t6a t6b))
  have t7 := l1_C_pair_bound h2ħ (l1_pair_bound ha02.2.1 hb20.2.2.2.1)
  have h1 := l1Norm_add_le (A.a20 * B.a01) (A.a11 * B.a10)
  have h2 := l1Norm_add_le (A.a20 * B.a01 + A.a11 * B.a10) (A.a10 * B.a11)
  have h3 := l1Norm_add_le (A.a20 * B.a01 + A.a11 * B.a10 + A.a10 * B.a11) (A.a01 * B.a20)
  have h4 := l1Norm_add_le (A.a20 * B.a01 + A.a11 * B.a10 + A.a10 * B.a11 + A.a01 * B.a20)
    (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a11))
  have h5 := l1Norm_add_le (A.a20 * B.a01 + A.a11 * B.a10 + A.a10 * B.a11 + A.a01 * B.a20 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a11)) (MvPolynomial.C ħ * (A.a11 * dq B.a11 + A.a11 * dx B.a20))
  have h6 := l1Norm_add_le (A.a20 * B.a01 + A.a11 * B.a10 + A.a10 * B.a11 + A.a01 * B.a20 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a11) +
    MvPolynomial.C ħ * (A.a11 * dq B.a11 + A.a11 * dx B.a20)) (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a20))
  omega

private lemma l1_p12_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p12 ħ A B) ≤ 16 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp)
  have hb11 := hB B.a11 (by simp); have hb02 := hB B.a02 (by simp)
  have hb10 := hB B.a10 (by simp); have hb01 := hB B.a01 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  unfold p12
  have t1 := l1_pair_bound ha11.2.1 hb01.2.1
  have t2 := l1_pair_bound ha02.2.1 hb10.2.1
  have t3 := l1_pair_bound ha10.2.1 hb02.2.1
  have t4 := l1_pair_bound ha01.2.1 hb11.2.1
  have t5 := l1_C_pair_bound h2ħ (l1_pair_bound ha20.2.1 hb02.2.2.1)
  have t6a := l1_pair_bound ha11.2.1 hb02.2.2.2.1
  have t6b := l1_pair_bound ha11.2.1 hb11.2.2.1
  have t6 := l1_C_pair_bound hħ ((l1Norm_add_le _ _).trans (Nat.add_le_add t6a t6b))
  have t7 := l1_C_pair_bound h2ħ (l1_pair_bound ha02.2.1 hb11.2.2.2.1)
  have h1 := l1Norm_add_le (A.a11 * B.a01) (A.a02 * B.a10)
  have h2 := l1Norm_add_le (A.a11 * B.a01 + A.a02 * B.a10) (A.a10 * B.a02)
  have h3 := l1Norm_add_le (A.a11 * B.a01 + A.a02 * B.a10 + A.a10 * B.a02) (A.a01 * B.a11)
  have h4 := l1Norm_add_le (A.a11 * B.a01 + A.a02 * B.a10 + A.a10 * B.a02 + A.a01 * B.a11)
    (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a02))
  have h5 := l1Norm_add_le (A.a11 * B.a01 + A.a02 * B.a10 + A.a10 * B.a02 + A.a01 * B.a11 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a02)) (MvPolynomial.C ħ * (A.a11 * dq B.a02 + A.a11 * dx B.a11))
  have h6 := l1Norm_add_le (A.a11 * B.a01 + A.a02 * B.a10 + A.a10 * B.a02 + A.a01 * B.a11 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a02) +
    MvPolynomial.C ħ * (A.a11 * dq B.a02 + A.a11 * dx B.a11)) (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a11))
  omega

private lemma l1_p03_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p03 ħ A B) ≤ 8 * (N * N) := by
  have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp); have ha01 := hA A.a01 (by simp)
  have hb02 := hB B.a02 (by simp); have hb01 := hB B.a01 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  unfold p03
  have t1 := l1_pair_bound ha02.2.1 hb01.2.1
  have t2 := l1_pair_bound ha01.2.1 hb02.2.1
  have t3 := l1_C_pair_bound hħ (l1_pair_bound ha11.2.1 hb02.2.2.1)
  have t4 := l1_C_pair_bound h2ħ (l1_pair_bound ha02.2.1 hb02.2.2.2.1)
  have h1 := l1Norm_add_le (A.a02 * B.a01) (A.a01 * B.a02)
  have h2 := l1Norm_add_le (A.a02 * B.a01 + A.a01 * B.a02) (MvPolynomial.C ħ * (A.a11 * dx B.a02))
  have h3 := l1Norm_add_le (A.a02 * B.a01 + A.a01 * B.a02 + MvPolynomial.C ħ * (A.a11 * dx B.a02))
    (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a02))
  omega

private lemma l1_add3_le (u v w : MvPolynomial (Fin 2) ℤ) {M : ℕ}
    (hu : l1Norm u ≤ M) (hv : l1Norm v ≤ M) (hw : l1Norm w ≤ M) :
    l1Norm (u + v + w) ≤ 3 * M := by
  have h1 := l1Norm_add_le u v
  have h2 := l1Norm_add_le (u + v) w
  omega

private lemma l1_add4_le (u v w z : MvPolynomial (Fin 2) ℤ) {M : ℕ}
    (hu : l1Norm u ≤ M) (hv : l1Norm v ≤ M) (hw : l1Norm w ≤ M) (hz : l1Norm z ≤ M) :
    l1Norm (u + v + w + z) ≤ 4 * M := by
  have h1 := l1_add3_le u v w hu hv hw
  have h2 := l1Norm_add_le (u + v + w) z
  omega

private lemma l1_p20_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p20 ħ A B) ≤ 25 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb20 := hB B.a20 (by simp); have hb10 := hB B.a10 (by simp); have hb00 := hB B.a00 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p20
  have s1 := l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb00.2.1) (l1_pair_bound ha10.2.1 hb10.2.1)
    (l1_pair_bound ha00.2.1 hb20.2.1)
  have s2 := l1_C_pair_bound h2ħ (l1_pair_bound ha20.2.1 hb10.2.2.1)
  have s3 := l1_C_pair_bound hħ (l1_add3_le _ _ _ (l1_pair_bound ha11.2.1 hb10.2.2.2.1)
    (l1_pair_bound ha10.2.1 hb20.2.2.1) (l1_pair_bound ha01.2.1 hb20.2.2.2.1))
  have s4 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb20.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb20.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb20.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a20 * B.a00 + A.a10 * B.a10 + A.a00 * B.a20)
    (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a10))
  have h2 := l1Norm_add_le (A.a20 * B.a00 + A.a10 * B.a10 + A.a00 * B.a20 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a10))
    (MvPolynomial.C ħ * (A.a11 * dq B.a10 + A.a10 * dx B.a20 + A.a01 * dq B.a20))
  have h3 := l1Norm_add_le (A.a20 * B.a00 + A.a10 * B.a10 + A.a00 * B.a20 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a10) +
    MvPolynomial.C ħ * (A.a11 * dq B.a10 + A.a10 * dx B.a20 + A.a01 * dq B.a20))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a20 + A.a11 * dxq B.a20 + A.a02 * dqq B.a20))
  omega

private lemma l1_p11_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p11 ħ A B) ≤ 32 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb11 := hB B.a11 (by simp); have hb10 := hB B.a10 (by simp); have hb01 := hB B.a01 (by simp)
  have hb00 := hB B.a00 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p11
  have s1 := l1_add4_le _ _ _ _ (l1_pair_bound ha11.2.1 hb00.2.1) (l1_pair_bound ha10.2.1 hb01.2.1)
    (l1_pair_bound ha01.2.1 hb10.2.1) (l1_pair_bound ha00.2.1 hb11.2.1)
  have s2 := l1_C_pair_bound h2ħ ((l1Norm_add_le _ _).trans
    (Nat.add_le_add (l1_pair_bound ha20.2.1 hb01.2.2.1) (l1_pair_bound ha02.2.1 hb10.2.2.2.1)))
  have s3 := l1_C_pair_bound hħ (l1_add4_le _ _ _ _ (l1_pair_bound ha11.2.1 hb01.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb10.2.2.1) (l1_pair_bound ha10.2.1 hb11.2.2.1)
    (l1_pair_bound ha01.2.1 hb11.2.2.2.1))
  have s4 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb11.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb11.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb11.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a11 * B.a00 + A.a10 * B.a01 + A.a01 * B.a10 + A.a00 * B.a11)
    (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a01 + A.a02 * dq B.a10))
  have h2 := l1Norm_add_le (A.a11 * B.a00 + A.a10 * B.a01 + A.a01 * B.a10 + A.a00 * B.a11 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a01 + A.a02 * dq B.a10))
    (MvPolynomial.C ħ * (A.a11 * dq B.a01 + A.a11 * dx B.a10 + A.a10 * dx B.a11 + A.a01 * dq B.a11))
  have h3 := l1Norm_add_le (A.a11 * B.a00 + A.a10 * B.a01 + A.a01 * B.a10 + A.a00 * B.a11 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a01 + A.a02 * dq B.a10) +
    MvPolynomial.C ħ * (A.a11 * dq B.a01 + A.a11 * dx B.a10 + A.a10 * dx B.a11 + A.a01 * dq B.a11))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a11 + A.a11 * dxq B.a11 + A.a02 * dqq B.a11))
  omega

private lemma l1_p02_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p02 ħ A B) ≤ 25 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb02 := hB B.a02 (by simp); have hb01 := hB B.a01 (by simp); have hb00 := hB B.a00 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p02
  have s1 := l1_add3_le _ _ _ (l1_pair_bound ha02.2.1 hb00.2.1) (l1_pair_bound ha01.2.1 hb01.2.1)
    (l1_pair_bound ha00.2.1 hb02.2.1)
  have s2 := l1_C_pair_bound h2ħ (l1_pair_bound ha02.2.1 hb01.2.2.2.1)
  have s3 := l1_C_pair_bound hħ (l1_add3_le _ _ _ (l1_pair_bound ha11.2.1 hb01.2.2.1)
    (l1_pair_bound ha10.2.1 hb02.2.2.1) (l1_pair_bound ha01.2.1 hb02.2.2.2.1))
  have s4 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb02.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb02.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb02.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a02 * B.a00 + A.a01 * B.a01 + A.a00 * B.a02)
    (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a01))
  have h2 := l1Norm_add_le (A.a02 * B.a00 + A.a01 * B.a01 + A.a00 * B.a02 +
    MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a01))
    (MvPolynomial.C ħ * (A.a11 * dx B.a01 + A.a10 * dx B.a02 + A.a01 * dq B.a02))
  have h3 := l1Norm_add_le (A.a02 * B.a00 + A.a01 * B.a01 + A.a00 * B.a02 +
    MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a01) +
    MvPolynomial.C ħ * (A.a11 * dx B.a01 + A.a10 * dx B.a02 + A.a01 * dq B.a02))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a02 + A.a11 * dxq B.a02 + A.a02 * dqq B.a02))
  omega

private lemma l1_p10_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p10 ħ A B) ≤ 24 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb10 := hB B.a10 (by simp); have hb00 := hB B.a00 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p10
  have s1 := (l1Norm_add_le _ _).trans (Nat.add_le_add (l1_pair_bound ha10.2.1 hb00.2.1)
    (l1_pair_bound ha00.2.1 hb10.2.1))
  have s2 := l1_C_pair_bound h2ħ (l1_pair_bound ha20.2.1 hb00.2.2.1)
  have s3 := l1_C_pair_bound hħ (l1_add3_le _ _ _ (l1_pair_bound ha11.2.1 hb00.2.2.2.1)
    (l1_pair_bound ha10.2.1 hb10.2.2.1) (l1_pair_bound ha01.2.1 hb10.2.2.2.1))
  have s4 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb10.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb10.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb10.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a10 * B.a00 + A.a00 * B.a10) (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a00))
  have h2 := l1Norm_add_le (A.a10 * B.a00 + A.a00 * B.a10 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a00))
    (MvPolynomial.C ħ * (A.a11 * dq B.a00 + A.a10 * dx B.a10 + A.a01 * dq B.a10))
  have h3 := l1Norm_add_le (A.a10 * B.a00 + A.a00 * B.a10 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a00) +
    MvPolynomial.C ħ * (A.a11 * dq B.a00 + A.a10 * dx B.a10 + A.a01 * dq B.a10))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a10 + A.a11 * dxq B.a10 + A.a02 * dqq B.a10))
  omega

private lemma l1_p01_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p01 ħ A B) ≤ 24 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb01 := hB B.a01 (by simp); have hb00 := hB B.a00 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p01
  have s1 := (l1Norm_add_le _ _).trans (Nat.add_le_add (l1_pair_bound ha01.2.1 hb00.2.1)
    (l1_pair_bound ha00.2.1 hb01.2.1))
  have s2 := l1_C_pair_bound h2ħ (l1_pair_bound ha02.2.1 hb00.2.2.2.1)
  have s3 := l1_C_pair_bound hħ (l1_add3_le _ _ _ (l1_pair_bound ha11.2.1 hb00.2.2.1)
    (l1_pair_bound ha10.2.1 hb01.2.2.1) (l1_pair_bound ha01.2.1 hb01.2.2.2.1))
  have s4 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb01.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb01.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb01.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a01 * B.a00 + A.a00 * B.a01) (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a00))
  have h2 := l1Norm_add_le (A.a01 * B.a00 + A.a00 * B.a01 + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a00))
    (MvPolynomial.C ħ * (A.a11 * dx B.a00 + A.a10 * dx B.a01 + A.a01 * dq B.a01))
  have h3 := l1Norm_add_le (A.a01 * B.a00 + A.a00 * B.a01 + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a00) +
    MvPolynomial.C ħ * (A.a11 * dx B.a00 + A.a10 * dx B.a01 + A.a01 * dq B.a01))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a01 + A.a11 * dxq B.a01 + A.a02 * dqq B.a01))
  omega

private lemma l1_p00_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p00 ħ A B) ≤ 17 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb00 := hB B.a00 (by simp)
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p00
  have s1 := l1_pair_bound ha00.2.1 hb00.2.1
  have s2 := l1_C_pair_bound hħ ((l1Norm_add_le _ _).trans
    (Nat.add_le_add (l1_pair_bound ha10.2.1 hb00.2.2.1) (l1_pair_bound ha01.2.1 hb00.2.2.2.1)))
  have s3 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb00.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb00.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb00.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a00 * B.a00) (MvPolynomial.C ħ * (A.a10 * dx B.a00 + A.a01 * dq B.a00))
  have h2 := l1Norm_add_le (A.a00 * B.a00 + MvPolynomial.C ħ * (A.a10 * dx B.a00 + A.a01 * dq B.a00))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a00 + A.a11 * dxq B.a00 + A.a02 * dqq B.a00))
  omega

-- `degQ ≤ KRON_DQ` for all 10 `p_ij` slots:
private lemma degQ_p30 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p30 ħ A B).support, m 1 ≤ KRON_DQ := by
  have h := degQ_p_bound hA hB
  unfold p30
  refine degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ ?_)
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1

private lemma degQ_p21 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p21 ħ A B).support, m 1 ≤ KRON_DQ := by
  have h := degQ_p_bound hA hB
  unfold p21
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le ?_ ?_))) (degQ_C_mul_le _ ?_)
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1

private lemma degQ_p12 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p12 ħ A B).support, m 1 ≤ KRON_DQ := by
  have h := degQ_p_bound hA hB
  unfold p12
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le ?_ ?_))) (degQ_C_mul_le _ ?_)
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1

private lemma degQ_p03 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p03 ħ A B).support, m 1 ≤ KRON_DQ := by
  have h := degQ_p_bound hA hB
  unfold p03
  refine degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ ?_)
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1

private lemma degQ_p20 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p20 ħ A B).support, m 1 ≤ KRON_DQ := by
  have h := degQ_p_bound hA hB
  unfold p20
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

private lemma degQ_p11 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p11 ħ A B).support, m 1 ≤ KRON_DQ := by
  have h := degQ_p_bound hA hB
  unfold p11
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_)
    (degQ_C_mul_le _ (degQ_add_le ?_ ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

private lemma degQ_p02 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p02 ħ A B).support, m 1 ≤ KRON_DQ := by
  have h := degQ_p_bound hA hB
  unfold p02
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

private lemma degQ_p10 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p10 ħ A B).support, m 1 ≤ KRON_DQ := by
  have h := degQ_p_bound hA hB
  unfold p10
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

private lemma degQ_p01 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p01 ħ A B).support, m 1 ≤ KRON_DQ := by
  have h := degQ_p_bound hA hB
  unfold p01
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

private lemma degQ_p00 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p00 ħ A B).support, m 1 ≤ KRON_DQ := by
  have h := degQ_p_bound hA hB
  unfold p00
  refine degQ_add_le (degQ_add_le ?_ (degQ_C_mul_le _ (degQ_add_le ?_ ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

/-- Soundness theorem on `MvQuadOp`: if `A, B` are bounded by `pow2_480`, `|ħ| ≤ 2`,
    `|target| < pow2_480_sq`, and all 10 commutator slots evaluate to `0` at `(KRON_BX, KRON_BQ)`,
    then `[A.toWeyl ħ, B.toWeyl ħ] = algebraMap ℤ _ target`. -/
theorem comm_eq_of_kron {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {target : ℤ}
    (hA : A.Bounded pow2_480) (hB : B.Bounded pow2_480) (ht : target.natAbs < pow2_480_sq)
    (e30 : MvPolynomial.eval ![KRON_BX, KRON_BQ] (c30 ħ A B) = 0)
    (e21 : MvPolynomial.eval ![KRON_BX, KRON_BQ] (c21 ħ A B) = 0)
    (e12 : MvPolynomial.eval ![KRON_BX, KRON_BQ] (c12 ħ A B) = 0)
    (e03 : MvPolynomial.eval ![KRON_BX, KRON_BQ] (c03 ħ A B) = 0)
    (e20 : MvPolynomial.eval ![KRON_BX, KRON_BQ] (c20 ħ A B) = 0)
    (e11 : MvPolynomial.eval ![KRON_BX, KRON_BQ] (c11 ħ A B) = 0)
    (e02 : MvPolynomial.eval ![KRON_BX, KRON_BQ] (c02 ħ A B) = 0)
    (e10 : MvPolynomial.eval ![KRON_BX, KRON_BQ] (c10 ħ A B) = 0)
    (e01 : MvPolynomial.eval ![KRON_BX, KRON_BQ] (c01 ħ A B) = 0)
    (e00 : MvPolynomial.eval ![KRON_BX, KRON_BQ] (c00 ħ A B target) = 0) :
    A.toWeyl ħ * B.toWeyl ħ - B.toWeyl ħ * A.toWeyl ħ = algebraMap ℤ _ target := by
  have hsub0 : ∀ {P Q : MvPolynomial (Fin 2) ℤ} {k : ℕ}, k ≤ 100 →
      l1Norm P ≤ k * pow2_480_sq → l1Norm Q ≤ k * pow2_480_sq →
      l1Norm (P - Q) < KRON_M := by
    intro P Q k hk hP hQ
    have h1 : l1Norm (P - Q) ≤ 200 * pow2_480_sq := by
      have := l1Norm_sub_le P Q; nlinarith
    have h0 : (0 : ℕ) < pow2_480_sq := by rw [pow2_480_sq_eq]; positivity
    exact by simpa using comm_slot_bound_lt_KRON_M h1 h0
  apply comm_eq_of_slots_zero ħ A B target
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p30 hA hB) (degQ_p30 hB hA))
      (hsub0 (by decide) (l1_p30_le hħ hA hB) (l1_p30_le hħ hB hA)) e30
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p21 hA hB) (degQ_p21 hB hA))
      (hsub0 (by decide) (l1_p21_le hħ hA hB) (l1_p21_le hħ hB hA)) e21
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p12 hA hB) (degQ_p12 hB hA))
      (hsub0 (by decide) (l1_p12_le hħ hA hB) (l1_p12_le hħ hB hA)) e12
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p03 hA hB) (degQ_p03 hB hA))
      (hsub0 (by decide) (l1_p03_le hħ hA hB) (l1_p03_le hħ hB hA)) e03
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p20 hA hB) (degQ_p20 hB hA))
      (hsub0 (by decide) (l1_p20_le hħ hA hB) (l1_p20_le hħ hB hA)) e20
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p11 hA hB) (degQ_p11 hB hA))
      (hsub0 (by decide) (l1_p11_le hħ hA hB) (l1_p11_le hħ hB hA)) e11
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p02 hA hB) (degQ_p02 hB hA))
      (hsub0 (by decide) (l1_p02_le hħ hA hB) (l1_p02_le hħ hB hA)) e02
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p10 hA hB) (degQ_p10 hB hA))
      (hsub0 (by decide) (l1_p10_le hħ hA hB) (l1_p10_le hħ hB hA)) e10
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p01 hA hB) (degQ_p01 hB hA))
      (hsub0 (by decide) (l1_p01_le hħ hA hB) (l1_p01_le hħ hB hA)) e01
  · refine mvPoly2_eq_zero_of_kron _
      (degQ_sub_le (degQ_sub_le (degQ_p00 hA hB) (degQ_p00 hB hA)) (degQ_C_le target KRON_DQ)) ?_ e00
    have h1 := l1Norm_sub_le (p00 ħ A B - p00 ħ B A) (MvPolynomial.C target)
    have h2 := l1Norm_sub_le (p00 ħ A B) (p00 ħ B A)
    have h3 := l1_p00_le hħ hA hB
    have h4 := l1_p00_le hħ hB hA
    rw [l1Norm_C] at h1
    have hle : l1Norm (p00 ħ A B - p00 ħ B A) ≤ 200 * pow2_480_sq := by
      change l1Norm (p00 ħ A B - p00 ħ B A) ≤ 200 * (pow2_480 * pow2_480)
      omega
    exact lt_of_le_of_lt h1 (comm_slot_bound_lt_KRON_M hle ht)

end

end MvQuadOp

/-! ### Section 4: Computable `FormalQuadOp`, Jet Evaluation & 4-Point `ħ`-Interpolation -/

/-- Computable cleared-integer formal-`ħ` quadratic-momentum operator
    `A(ħ) = (c20 P² + c11 PZ + c02 Z² + c10_0 P + c01_0 Z + c00_0)
          + ħ (c10_1 P + c01_1 Z + c00_1) + ħ² c00_2`. -/
structure FormalQuadOp where
  c20 : BPoly
  c11 : BPoly
  c02 : BPoly
  c10_0 : BPoly
  c01_0 : BPoly
  c00_0 : BPoly
  c10_1 : BPoly
  c01_1 : BPoly
  c00_1 : BPoly
  c00_2 : BPoly

/-- Computable 2-jet of a single `BPoly` evaluated at `(Bx, Bq)`. -/
structure SlotJet where
  v : ℤ
  dx : ℤ
  dq : ℤ
  dxx : ℤ
  dxq : ℤ
  dqq : ℤ

def bpolyJet (Bx Bq : ℤ) (p : BPoly) : SlotJet :=
  let px := bpolyDx p
  let pq := bpolyDq p
  { v   := bpolyEval Bx Bq p
    dx  := bpolyEval Bx Bq px
    dq  := bpolyEval Bx Bq pq
    dxx := bpolyEval Bx Bq (bpolyDx px)
    dxq := bpolyEval Bx Bq (bpolyDx pq)
    dqq := bpolyEval Bx Bq (bpolyDq pq) }

def SlotJet.addLin (a b : SlotJet) (h : ℤ) : SlotJet :=
  { v   := a.v + h * b.v
    dx  := a.dx + h * b.dx
    dq  := a.dq + h * b.dq
    dxx := a.dxx + h * b.dxx
    dxq := a.dxq + h * b.dxq
    dqq := a.dqq + h * b.dqq }

def SlotJet.addQuad (a b c : SlotJet) (h : ℤ) : SlotJet :=
  let h2 := h * h
  { v   := a.v + h * b.v + h2 * c.v
    dx  := a.dx + h * b.dx + h2 * c.dx
    dq  := a.dq + h * b.dq + h2 * c.dq
    dxx := a.dxx + h * b.dxx + h2 * c.dxx
    dxq := a.dxq + h * b.dxq + h2 * c.dxq
    dqq := a.dqq + h * b.dqq + h2 * c.dqq }

structure QuadJet where
  s20 : SlotJet
  s11 : SlotJet
  s02 : SlotJet
  s10 : SlotJet
  s01 : SlotJet
  s00 : SlotJet

structure FormalJet where
  j20 : SlotJet
  j11 : SlotJet
  j02 : SlotJet
  j10_0 : SlotJet
  j01_0 : SlotJet
  j00_0 : SlotJet
  j10_1 : SlotJet
  j01_1 : SlotJet
  j00_1 : SlotJet
  j00_2 : SlotJet

def FormalQuadOp.evalJet (Bx Bq : ℤ) (op : FormalQuadOp) : FormalJet :=
  { j20   := bpolyJet Bx Bq op.c20
    j11   := bpolyJet Bx Bq op.c11
    j02   := bpolyJet Bx Bq op.c02
    j10_0 := bpolyJet Bx Bq op.c10_0
    j01_0 := bpolyJet Bx Bq op.c01_0
    j00_0 := bpolyJet Bx Bq op.c00_0
    j10_1 := bpolyJet Bx Bq op.c10_1
    j01_1 := bpolyJet Bx Bq op.c01_1
    j00_1 := bpolyJet Bx Bq op.c00_1
    j00_2 := bpolyJet Bx Bq op.c00_2 }

def FormalJet.spec (h : ℤ) (J : FormalJet) : QuadJet :=
  { s20 := J.j20
    s11 := J.j11
    s02 := J.j02
    s10 := J.j10_0.addLin J.j10_1 h
    s01 := J.j01_0.addLin J.j01_1 h
    s00 := J.j00_0.addQuad J.j00_1 J.j00_2 h }

-- Computable evaluation of all 10 product slots on `QuadJet` (exact mirror of `MvQuadOp.p30..p00`):
def QuadJet.jp30 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s20.v * B.s10.v + A.s10.v * B.s20.v +
  2 * ħ * (A.s20.v * B.s20.dx) + ħ * (A.s11.v * B.s20.dq)

def QuadJet.jp21 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s20.v * B.s01.v + A.s11.v * B.s10.v + A.s10.v * B.s11.v + A.s01.v * B.s20.v +
  2 * ħ * (A.s20.v * B.s11.dx) +
  ħ * (A.s11.v * B.s11.dq + A.s11.v * B.s20.dx) +
  2 * ħ * (A.s02.v * B.s20.dq)

def QuadJet.jp12 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s11.v * B.s01.v + A.s02.v * B.s10.v + A.s10.v * B.s02.v + A.s01.v * B.s11.v +
  2 * ħ * (A.s20.v * B.s02.dx) +
  ħ * (A.s11.v * B.s02.dq + A.s11.v * B.s11.dx) +
  2 * ħ * (A.s02.v * B.s11.dq)

def QuadJet.jp03 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s02.v * B.s01.v + A.s01.v * B.s02.v +
  ħ * (A.s11.v * B.s02.dx) + 2 * ħ * (A.s02.v * B.s02.dq)

def QuadJet.jp20 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s20.v * B.s00.v + A.s10.v * B.s10.v + A.s00.v * B.s20.v +
  2 * ħ * (A.s20.v * B.s10.dx) +
  ħ * (A.s11.v * B.s10.dq + A.s10.v * B.s20.dx + A.s01.v * B.s20.dq) +
  (ħ * ħ) * (A.s20.v * B.s20.dxx + A.s11.v * B.s20.dxq + A.s02.v * B.s20.dqq)

def QuadJet.jp11 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s11.v * B.s00.v + A.s10.v * B.s01.v + A.s01.v * B.s10.v + A.s00.v * B.s11.v +
  2 * ħ * (A.s20.v * B.s01.dx + A.s02.v * B.s10.dq) +
  ħ * (A.s11.v * B.s01.dq + A.s11.v * B.s10.dx + A.s10.v * B.s11.dx + A.s01.v * B.s11.dq) +
  (ħ * ħ) * (A.s20.v * B.s11.dxx + A.s11.v * B.s11.dxq + A.s02.v * B.s11.dqq)

def QuadJet.jp02 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s02.v * B.s00.v + A.s01.v * B.s01.v + A.s00.v * B.s02.v +
  2 * ħ * (A.s02.v * B.s01.dq) +
  ħ * (A.s11.v * B.s01.dx + A.s10.v * B.s02.dx + A.s01.v * B.s02.dq) +
  (ħ * ħ) * (A.s20.v * B.s02.dxx + A.s11.v * B.s02.dxq + A.s02.v * B.s02.dqq)

def QuadJet.jp10 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s10.v * B.s00.v + A.s00.v * B.s10.v +
  2 * ħ * (A.s20.v * B.s00.dx) +
  ħ * (A.s11.v * B.s00.dq + A.s10.v * B.s10.dx + A.s01.v * B.s10.dq) +
  (ħ * ħ) * (A.s20.v * B.s10.dxx + A.s11.v * B.s10.dxq + A.s02.v * B.s10.dqq)

def QuadJet.jp01 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s01.v * B.s00.v + A.s00.v * B.s01.v +
  2 * ħ * (A.s02.v * B.s00.dq) +
  ħ * (A.s11.v * B.s00.dx + A.s10.v * B.s01.dx + A.s01.v * B.s01.dq) +
  (ħ * ħ) * (A.s20.v * B.s01.dxx + A.s11.v * B.s01.dxq + A.s02.v * B.s01.dqq)

def QuadJet.jp00 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s00.v * B.s00.v +
  ħ * (A.s10.v * B.s00.dx + A.s01.v * B.s00.dq) +
  (ħ * ħ) * (A.s20.v * B.s00.dxx + A.s11.v * B.s00.dxq + A.s02.v * B.s00.dqq)

def checkCommJet (ħ : ℤ) (A B : QuadJet) (target : ℤ) : Bool :=
  (A.jp30 ħ B - B.jp30 ħ A == 0) &&
  (A.jp21 ħ B - B.jp21 ħ A == 0) &&
  (A.jp12 ħ B - B.jp12 ħ A == 0) &&
  (A.jp03 ħ B - B.jp03 ħ A == 0) &&
  (A.jp20 ħ B - B.jp20 ħ A == 0) &&
  (A.jp11 ħ B - B.jp11 ħ A == 0) &&
  (A.jp02 ħ B - B.jp02 ħ A == 0) &&
  (A.jp10 ħ B - B.jp10 ħ A == 0) &&
  (A.jp01 ħ B - B.jp01 ħ A == 0) &&
  (A.jp00 ħ B - B.jp00 ħ A - target == 0)

def bpolySlotBoundOk (p : BPoly) (degLim normLim : ℕ) : Bool :=
  let px := bpolyDx p
  let pq := bpolyDq p
  (bpolyMaxQDeg p ≤ degLim) &&
  (bpolyL1 p ≤ normLim) &&
  (bpolyL1 px ≤ normLim) &&
  (bpolyL1 pq ≤ normLim) &&
  (bpolyL1 (bpolyDx px) ≤ normLim) &&
  (bpolyL1 (bpolyDx pq) ≤ normLim) &&
  (bpolyL1 (bpolyDq pq) ≤ normLim)

def FormalQuadOp.boundOk (op : FormalQuadOp) : Bool :=
  bpolySlotBoundOk op.c20 23 pow2_477 &&
  bpolySlotBoundOk op.c11 23 pow2_477 &&
  bpolySlotBoundOk op.c02 23 pow2_477 &&
  bpolySlotBoundOk op.c10_0 23 pow2_477 &&
  bpolySlotBoundOk op.c01_0 23 pow2_477 &&
  bpolySlotBoundOk op.c00_0 23 pow2_477 &&
  bpolySlotBoundOk op.c10_1 23 pow2_477 &&
  bpolySlotBoundOk op.c01_1 23 pow2_477 &&
  bpolySlotBoundOk op.c00_1 23 pow2_477 &&
  bpolySlotBoundOk op.c00_2 23 pow2_477

noncomputable def FormalQuadOp.toMv (h : ℤ) (op : FormalQuadOp) : MvQuadOp :=
  { a20 := bpolyToMv op.c20
    a11 := bpolyToMv op.c11
    a02 := bpolyToMv op.c02
    a10 := bpolyToMv op.c10_0 + MvPolynomial.C h * bpolyToMv op.c10_1
    a01 := bpolyToMv op.c01_0 + MvPolynomial.C h * bpolyToMv op.c01_1
    a00 := bpolyToMv op.c00_0 + MvPolynomial.C h * bpolyToMv op.c00_1 +
           MvPolynomial.C (h * h) * bpolyToMv op.c00_2 }

private lemma bpolySlotBoundOk_sound {p : BPoly} {degLim normLim : ℕ}
    (h : bpolySlotBoundOk p degLim normLim = true) :
    (∀ m ∈ (bpolyToMv p).support, m 1 ≤ degLim) ∧
    l1Norm (bpolyToMv p) ≤ normLim ∧
    l1Norm (mvDeriv 0 (bpolyToMv p)) ≤ normLim ∧
    l1Norm (mvDeriv 1 (bpolyToMv p)) ≤ normLim ∧
    l1Norm (mvDeriv 0 (mvDeriv 0 (bpolyToMv p))) ≤ normLim ∧
    l1Norm (mvDeriv 0 (mvDeriv 1 (bpolyToMv p))) ≤ normLim ∧
    l1Norm (mvDeriv 1 (mvDeriv 1 (bpolyToMv p))) ≤ normLim := by
  unfold bpolySlotBoundOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hd, h0⟩, hx⟩, hq⟩, hxx⟩, hxq⟩, hqq⟩
  refine ⟨degQ_mono (degQ_bpolyToMv_le p) hd,
          (l1Norm_bpolyToMv_le p).trans h0,
          by rw [← bpolyToMv_dx]; exact (l1Norm_bpolyToMv_le _).trans hx,
          by rw [← bpolyToMv_dq]; exact (l1Norm_bpolyToMv_le _).trans hq,
          by rw [← bpolyToMv_dx, ← bpolyToMv_dx]; exact (l1Norm_bpolyToMv_le _).trans hxx,
          by rw [← bpolyToMv_dq, ← bpolyToMv_dx]; exact (l1Norm_bpolyToMv_le _).trans hxq,
          by rw [← bpolyToMv_dq, ← bpolyToMv_dq]; exact (l1Norm_bpolyToMv_le _).trans hqq⟩

private lemma bpolyJet_spec (Bx Bq : ℤ) (p : BPoly) :
    let J := bpolyJet Bx Bq p
    let f := bpolyToMv p
    J.v = MvPolynomial.eval ![Bx, Bq] f ∧
    J.dx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 f) ∧
    J.dq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 f) ∧
    J.dxx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 0 f)) ∧
    J.dxq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 1 f)) ∧
    J.dqq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 (mvDeriv 1 f)) := by
  dsimp only [bpolyJet]
  refine ⟨bpolyEval_eq_eval Bx Bq p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bpolyEval_eq_eval, bpolyToMv_dx]
  · rw [bpolyEval_eq_eval, bpolyToMv_dq]
  · rw [bpolyEval_eq_eval, bpolyToMv_dx, bpolyToMv_dx]
  · rw [bpolyEval_eq_eval, bpolyToMv_dx, bpolyToMv_dq]
  · rw [bpolyEval_eq_eval, bpolyToMv_dq, bpolyToMv_dq]

private lemma slotJet_eq_eval_lin (Bx Bq h : ℤ) (p0 p1 : BPoly) :
    let J := (bpolyJet Bx Bq p0).addLin (bpolyJet Bx Bq p1) h
    let f := bpolyToMv p0 + MvPolynomial.C h * bpolyToMv p1
    J.v = MvPolynomial.eval ![Bx, Bq] f ∧
    J.dx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 f) ∧
    J.dq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 f) ∧
    J.dxx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 0 f)) ∧
    J.dxq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 1 f)) ∧
    J.dqq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 (mvDeriv 1 f)) := by
  have h0 := bpolyJet_spec Bx Bq p0
  have h1 := bpolyJet_spec Bx Bq p1
  dsimp only at h0 h1
  dsimp only [SlotJet.addLin]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_add, map_mul, MvPolynomial.eval_C, h0.1, h1.1]
  · rw [mvDeriv_add, mvDeriv_C_mul, map_add, map_mul, MvPolynomial.eval_C, h0.2.1, h1.2.1]
  · rw [mvDeriv_add, mvDeriv_C_mul, map_add, map_mul, MvPolynomial.eval_C, h0.2.2.1, h1.2.2.1]
  · rw [mvDeriv_add, mvDeriv_C_mul, mvDeriv_add, mvDeriv_C_mul, map_add, map_mul, MvPolynomial.eval_C, h0.2.2.2.1, h1.2.2.2.1]
  · rw [mvDeriv_add, mvDeriv_C_mul, mvDeriv_add, mvDeriv_C_mul, map_add, map_mul, MvPolynomial.eval_C, h0.2.2.2.2.1, h1.2.2.2.2.1]
  · rw [mvDeriv_add, mvDeriv_C_mul, mvDeriv_add, mvDeriv_C_mul, map_add, map_mul, MvPolynomial.eval_C, h0.2.2.2.2.2, h1.2.2.2.2.2]

private lemma slotJet_eq_eval_quad (Bx Bq h : ℤ) (p0 p1 p2 : BPoly) :
    let J := (bpolyJet Bx Bq p0).addQuad (bpolyJet Bx Bq p1) (bpolyJet Bx Bq p2) h
    let f := bpolyToMv p0 + MvPolynomial.C h * bpolyToMv p1 + MvPolynomial.C (h * h) * bpolyToMv p2
    J.v = MvPolynomial.eval ![Bx, Bq] f ∧
    J.dx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 f) ∧
    J.dq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 f) ∧
    J.dxx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 0 f)) ∧
    J.dxq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 1 f)) ∧
    J.dqq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 (mvDeriv 1 f)) := by
  have h0 := bpolyJet_spec Bx Bq p0
  have h1 := bpolyJet_spec Bx Bq p1
  have h2 := bpolyJet_spec Bx Bq p2
  dsimp only at h0 h1 h2
  dsimp only [SlotJet.addQuad]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_mul, MvPolynomial.eval_C, h0.1, h1.1, h2.1]
  · rw [mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_C, h0.2.1, h1.2.1, h2.2.1]
  · rw [mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_C, h0.2.2.1, h1.2.2.1, h2.2.2.1]
  · rw [mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul,
        mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_C, h0.2.2.2.1, h1.2.2.2.1, h2.2.2.2.1]
  · rw [mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul,
        mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_C, h0.2.2.2.2.1, h1.2.2.2.2.1, h2.2.2.2.2.1]
  · rw [mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul,
        mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_C, h0.2.2.2.2.2, h1.2.2.2.2.2, h2.2.2.2.2.2]

lemma FormalQuadOp.toMv_bounded {op : FormalQuadOp} {h : ℤ}
    (hok : op.boundOk = true) (hh : h.natAbs ≤ 2) :
    (op.toMv h).Bounded pow2_480 := by
  unfold FormalQuadOp.boundOk at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h20, h11⟩, h02⟩, h10_0⟩, h01_0⟩, h00_0⟩, h10_1⟩, h01_1⟩, h00_1⟩, h00_2⟩
  have b20 := bpolySlotBoundOk_sound h20
  have b11 := bpolySlotBoundOk_sound h11
  have b02 := bpolySlotBoundOk_sound h02
  have b10_0 := bpolySlotBoundOk_sound h10_0
  have b01_0 := bpolySlotBoundOk_sound h01_0
  have b00_0 := bpolySlotBoundOk_sound h00_0
  have b10_1 := bpolySlotBoundOk_sound h10_1
  have b01_1 := bpolySlotBoundOk_sound h01_1
  have b00_1 := bpolySlotBoundOk_sound h00_1
  have b00_2 := bpolySlotBoundOk_sound h00_2
  have hle8 : pow2_477 ≤ pow2_480 := by unfold pow2_480; omega
  have hlin : ∀ {u v : MvPolynomial (Fin 2) ℤ}, l1Norm u ≤ pow2_477 → l1Norm v ≤ pow2_477 →
      l1Norm (u + MvPolynomial.C h * v) ≤ pow2_480 := by
    intro u v hu hv
    have h1 := l1Norm_add_le u (MvPolynomial.C h * v)
    rw [l1Norm_C_mul] at h1
    have h2 : h.natAbs * l1Norm v ≤ 2 * pow2_477 := Nat.mul_le_mul hh hv
    unfold pow2_480; omega
  have hquad : ∀ {u v w : MvPolynomial (Fin 2) ℤ},
      l1Norm u ≤ pow2_477 → l1Norm v ≤ pow2_477 → l1Norm w ≤ pow2_477 →
      l1Norm (u + MvPolynomial.C h * v + MvPolynomial.C (h * h) * w) ≤ pow2_480 := by
    intro u v w hu hv hw
    have h1 := l1Norm_add_le (u + MvPolynomial.C h * v) (MvPolynomial.C (h * h) * w)
    have h2 := l1Norm_add_le u (MvPolynomial.C h * v)
    rw [l1Norm_C_mul] at h1 h2
    have h3 : h.natAbs * l1Norm v ≤ 2 * pow2_477 := Nat.mul_le_mul hh hv
    have h4 : (h * h).natAbs * l1Norm w ≤ 4 * pow2_477 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (Nat.mul_le_mul hh hh) hw
    unfold pow2_480; omega
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false, FormalQuadOp.toMv] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨b20.1, b20.2.1.trans hle8, b20.2.2.1.trans hle8, b20.2.2.2.1.trans hle8,
           b20.2.2.2.2.1.trans hle8, b20.2.2.2.2.2.1.trans hle8, b20.2.2.2.2.2.2.trans hle8⟩
  · exact ⟨b11.1, b11.2.1.trans hle8, b11.2.2.1.trans hle8, b11.2.2.2.1.trans hle8,
           b11.2.2.2.2.1.trans hle8, b11.2.2.2.2.2.1.trans hle8, b11.2.2.2.2.2.2.trans hle8⟩
  · exact ⟨b02.1, b02.2.1.trans hle8, b02.2.2.1.trans hle8, b02.2.2.2.1.trans hle8,
           b02.2.2.2.2.1.trans hle8, b02.2.2.2.2.2.1.trans hle8, b02.2.2.2.2.2.2.trans hle8⟩
  · refine ⟨degQ_add_le b10_0.1 (degQ_C_mul_le h b10_1.1),
            hlin b10_0.2.1 b10_1.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [MvQuadOp.dx, MvQuadOp.dq, MvQuadOp.dxx, MvQuadOp.dxq, MvQuadOp.dqq,
                 mvDeriv_add, mvDeriv_C_mul]
    · exact hlin b10_0.2.2.1 b10_1.2.2.1
    · exact hlin b10_0.2.2.2.1 b10_1.2.2.2.1
    · exact hlin b10_0.2.2.2.2.1 b10_1.2.2.2.2.1
    · exact hlin b10_0.2.2.2.2.2.1 b10_1.2.2.2.2.2.1
    · exact hlin b10_0.2.2.2.2.2.2 b10_1.2.2.2.2.2.2
  · refine ⟨degQ_add_le b01_0.1 (degQ_C_mul_le h b01_1.1),
            hlin b01_0.2.1 b01_1.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [MvQuadOp.dx, MvQuadOp.dq, MvQuadOp.dxx, MvQuadOp.dxq, MvQuadOp.dqq,
                 mvDeriv_add, mvDeriv_C_mul]
    · exact hlin b01_0.2.2.1 b01_1.2.2.1
    · exact hlin b01_0.2.2.2.1 b01_1.2.2.2.1
    · exact hlin b01_0.2.2.2.2.1 b01_1.2.2.2.2.1
    · exact hlin b01_0.2.2.2.2.2.1 b01_1.2.2.2.2.2.1
    · exact hlin b01_0.2.2.2.2.2.2 b01_1.2.2.2.2.2.2
  · refine ⟨degQ_add_le (degQ_add_le b00_0.1 (degQ_C_mul_le h b00_1.1))
              (degQ_C_mul_le (h * h) b00_2.1),
            hquad b00_0.2.1 b00_1.2.1 b00_2.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [MvQuadOp.dx, MvQuadOp.dq, MvQuadOp.dxx, MvQuadOp.dxq, MvQuadOp.dqq,
                 mvDeriv_add, mvDeriv_C_mul]
    · exact hquad b00_0.2.2.1 b00_1.2.2.1 b00_2.2.2.1
    · exact hquad b00_0.2.2.2.1 b00_1.2.2.2.1 b00_2.2.2.2.1
    · exact hquad b00_0.2.2.2.2.1 b00_1.2.2.2.2.1 b00_2.2.2.2.2.1
    · exact hquad b00_0.2.2.2.2.2.1 b00_1.2.2.2.2.2.1 b00_2.2.2.2.2.2.1
    · exact hquad b00_0.2.2.2.2.2.2 b00_1.2.2.2.2.2.2 b00_2.2.2.2.2.2.2

/-- Soundness theorem connecting computable `checkCommJet` on `FormalQuadOp` to exact
    commutator equality in `WeylA2Param ℤ h`. -/
theorem formalQuadOp_comm_of_kron {A B : FormalQuadOp} {h target : ℤ}
    (hA : A.boundOk = true) (hB : B.boundOk = true)
    (hh : h.natAbs ≤ 2) (ht : target.natAbs < pow2_480_sq)
    (hcheck : checkCommJet h ((A.evalJet KRON_BX KRON_BQ).spec h)
                             ((B.evalJet KRON_BX KRON_BQ).spec h) target = true) :
    (A.toMv h).toWeyl h * (B.toMv h).toWeyl h - (B.toMv h).toWeyl h * (A.toMv h).toWeyl h =
    algebraMap ℤ _ target := by
  have hJ_A20 := bpolyJet_spec KRON_BX KRON_BQ A.c20
  have hJ_A11 := bpolyJet_spec KRON_BX KRON_BQ A.c11
  have hJ_A02 := bpolyJet_spec KRON_BX KRON_BQ A.c02
  have hJ_A10 := slotJet_eq_eval_lin KRON_BX KRON_BQ h A.c10_0 A.c10_1
  have hJ_A01 := slotJet_eq_eval_lin KRON_BX KRON_BQ h A.c01_0 A.c01_1
  have hJ_A00 := slotJet_eq_eval_quad KRON_BX KRON_BQ h A.c00_0 A.c00_1 A.c00_2
  have hJ_B20 := bpolyJet_spec KRON_BX KRON_BQ B.c20
  have hJ_B11 := bpolyJet_spec KRON_BX KRON_BQ B.c11
  have hJ_B02 := bpolyJet_spec KRON_BX KRON_BQ B.c02
  have hJ_B10 := slotJet_eq_eval_lin KRON_BX KRON_BQ h B.c10_0 B.c10_1
  have hJ_B01 := slotJet_eq_eval_lin KRON_BX KRON_BQ h B.c01_0 B.c01_1
  have hJ_B00 := slotJet_eq_eval_quad KRON_BX KRON_BQ h B.c00_0 B.c00_1 B.c00_2
  unfold checkCommJet at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e30, e21⟩, e12⟩, e03⟩, e20⟩, e11⟩, e02⟩, e10⟩, e01⟩, e00⟩
  apply MvQuadOp.comm_eq_of_kron hh (A.toMv_bounded hA hh) (B.toMv_bounded hB hh) ht
  · simpa only [MvQuadOp.c30, MvQuadOp.p30, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp30, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e30
  · simpa only [MvQuadOp.c21, MvQuadOp.p21, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp21, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e21
  · simpa only [MvQuadOp.c12, MvQuadOp.p12, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp12, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e12
  · simpa only [MvQuadOp.c03, MvQuadOp.p03, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp03, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e03
  · simpa only [MvQuadOp.c20, MvQuadOp.p20, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp20, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e20
  · simpa only [MvQuadOp.c11, MvQuadOp.p11, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp11, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e11
  · simpa only [MvQuadOp.c02, MvQuadOp.p02, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp02, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e02
  · simpa only [MvQuadOp.c10, MvQuadOp.p10, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp10, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e10
  · simpa only [MvQuadOp.c01, MvQuadOp.p01, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp01, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e01
  · simpa only [MvQuadOp.c00, MvQuadOp.p00, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp00, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e00

/-! #### Formal-`ħ` Embedding (`WeylA2Formal ℚ`) & 4-Point Interpolation -/

noncomputable section FormalEmbedding

/-- Embed `MvPolynomial (Fin 2) ℤ` into `WeylA2Formal ℚ = A₂(ℚ[ħ])` in the `(x, q)` subalgebra. -/
def mvToWeylFormal_Q : MvPolynomial (Fin 2) ℤ →+* WeylA2Formal ℚ where
  toFun P := P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ (Polynomial.C (c : ℚ))
  map_zero' := by simp [AddMonoidAlgebra.coeff_zero]
  map_one' := by
    have : (1 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 1 := rfl
    rw [this, MvPolynomial.sum_monomial_eq (by simp)]; rfl
  map_add' P Q := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => by simp)
      (fun m a b => by rw [Int.cast_add, map_add, WeylA2Param.single_add])
  map_mul' P Q := by
    have hmon : ∀ (m₁ m₂ : Fin 2 →₀ ℕ) (c₁ c₂ : ℤ),
        (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂).coeff.sum
          (fun m c => WeylA2Param.single (ħ := Polynomial.X) ⟨m 0, m 1, 0, 0⟩ (Polynomial.C (c : ℚ))) =
        WeylA2Param.single ⟨m₁ 0, m₁ 1, 0, 0⟩ (Polynomial.C (c₁ : ℚ)) *
        WeylA2Param.single ⟨m₂ 0, m₂ 1, 0, 0⟩ (Polynomial.C (c₂ : ℚ)) := by
      intro m₁ m₂ c₁ c₂
      rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.sum_monomial_eq (by simp)]
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2Param.embedInvX_single, WeylA2InvXParam.single_mul_single]
      unfold WeylA2InvXParam.mulMonom WeylA2InvXParam.pbwCoeff Monom4.shift PolyMonom4.toMonom4
      simp [WeylA2InvXParam.smul_single]
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ),
        (∑ i ∈ s, f i).coeff.sum
          (fun m c => WeylA2Param.single (ħ := Polynomial.X) ⟨m 0, m 1, 0, 0⟩ (Polynomial.C (c : ℚ))) =
        ∑ i ∈ s, (f i).coeff.sum
          (fun m c => WeylA2Param.single (ħ := Polynomial.X) ⟨m 0, m 1, 0, 0⟩ (Polynomial.C (c : ℚ))) := by
      intro ι s f; classical
      induction s using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.coeff_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => by simp)
          (fun m u v => by rw [Int.cast_add, map_add, WeylA2Param.single_add])
    conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
    conv_rhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
    rw [Finset.sum_mul, hsum, hsum, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [hmon, MvPolynomial.sum_monomial_eq (by simp), MvPolynomial.sum_monomial_eq (by simp)]

/-- Specialization ring homomorphism `WeylA2Formal ℚ →+* WeylA2Param ℚ h` sending `ħ ↦ h`. -/
def evalFormalAt (h : ℚ) : WeylA2Formal ℚ →+* WeylA2Param ℚ h :=
  WeylA2Param.mapBaseHom (Polynomial.evalRingHom h) (by simp)

/-- Canonical `ℚ`-embedding `WeylA2Param ℤ h →+* WeylA2Param ℚ (h : ℚ)`. -/
def castWeylIntToQ (h : ℤ) : WeylA2Param ℤ h →+* WeylA2Param ℚ (h : ℚ) :=
  WeylA2Param.mapBaseHom (Int.castRingHom ℚ) (by simp)

lemma evalFormalAt_mvToWeylFormal (h : ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    evalFormalAt (h : ℚ) (mvToWeylFormal_Q P) = castWeylIntToQ h (mvToWeyl h P) := by
  change evalFormalAt (h : ℚ) (P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ (Polynomial.C (c : ℚ))) =
    castWeylIntToQ h (P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ c)
  unfold Finsupp.sum
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [evalFormalAt, castWeylIntToQ]

/-- Exact cleared-integer formal-`ħ` operator in `WeylA2Formal ℚ`, divided by `D : ℤ`. -/
def FormalQuadOp.toWeylFormal_Q (D : ℤ) (op : FormalQuadOp) : WeylA2Formal ℚ :=
  let s : Polynomial ℚ := Polynomial.C ((1 : ℚ) / (D : ℚ))
  let hX : WeylA2Formal ℚ := algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X
  let hX2 : WeylA2Formal ℚ := algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.X ^ 2)
  algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) s * (
    mvToWeylFormal_Q (bpolyToMv op.c20) * (WeylA2Param.P * WeylA2Param.P) +
    mvToWeylFormal_Q (bpolyToMv op.c11) * (WeylA2Param.P * WeylA2Param.Z) +
    mvToWeylFormal_Q (bpolyToMv op.c02) * (WeylA2Param.Z * WeylA2Param.Z) +
    (mvToWeylFormal_Q (bpolyToMv op.c10_0) + hX * mvToWeylFormal_Q (bpolyToMv op.c10_1)) *
      WeylA2Param.P +
    (mvToWeylFormal_Q (bpolyToMv op.c01_0) + hX * mvToWeylFormal_Q (bpolyToMv op.c01_1)) *
      WeylA2Param.Z +
    (mvToWeylFormal_Q (bpolyToMv op.c00_0) + hX * mvToWeylFormal_Q (bpolyToMv op.c00_1) +
      hX2 * mvToWeylFormal_Q (bpolyToMv op.c00_2)))

/-- Canonical `ħ = 1` operator in `WeylA2 ℚ` obtained by specializing `toWeylFormal_Q` at `1`. -/
def FormalQuadOp.toWeyl_Q (D : ℤ) (op : FormalQuadOp) : WeylA2 ℚ :=
  evalFormalAt 1 (op.toWeylFormal_Q D)

lemma FormalQuadOp.evalFormalAt_toWeylFormal_Q (D h : ℤ) (op : FormalQuadOp) :
    evalFormalAt (h : ℚ) (op.toWeylFormal_Q D) =
    algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) ((1 : ℚ) / (D : ℚ)) *
      castWeylIntToQ h ((op.toMv h).toWeyl h) := by
  have hev_P : evalFormalAt (h : ℚ) WeylA2Param.P = WeylA2Param.P := by
    simp [evalFormalAt, WeylA2Param.P]
  have hev_Z : evalFormalAt (h : ℚ) WeylA2Param.Z = WeylA2Param.Z := by
    simp [evalFormalAt, WeylA2Param.Z]
  have hc_P : castWeylIntToQ h WeylA2Param.P = WeylA2Param.P := by
    simp [castWeylIntToQ, WeylA2Param.P]
  have hc_Z : castWeylIntToQ h WeylA2Param.Z = WeylA2Param.Z := by
    simp [castWeylIntToQ, WeylA2Param.Z]
  have hev_alg : ∀ p : Polynomial ℚ,
      evalFormalAt (h : ℚ) (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) p) =
      algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) (p.eval (h : ℚ)) := fun p => by
    change WeylA2Param.mapBaseHom (Polynomial.evalRingHom (h : ℚ)) _ (WeylA2Param.single PolyMonom4.one p) =
      WeylA2Param.single PolyMonom4.one (p.eval (h : ℚ))
    simp
  have hc_alg : ∀ c : ℤ,
      castWeylIntToQ h (algebraMap ℤ (WeylA2Param ℤ h) c) =
      algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) (c : ℚ) := fun c => by
    change WeylA2Param.mapBaseHom (Int.castRingHom ℚ) _ (WeylA2Param.single PolyMonom4.one c) =
      WeylA2Param.single PolyMonom4.one (c : ℚ)
    simp
  unfold FormalQuadOp.toWeylFormal_Q MvQuadOp.toWeyl FormalQuadOp.toMv
  simp only [map_mul, map_add, hev_P, hev_Z, hc_P, hc_Z, hev_alg, evalFormalAt_mvToWeylFormal,
             mvToWeyl_C, hc_alg, Polynomial.eval_C, Polynomial.eval_X, sq]

/-- A formal-`ħ` polynomial of degree `≤ 4` with zero constant term that vanishes at
    `1, -1, 2, -2` is identically zero. -/
lemma poly_eq_zero_of_eval_four (p : Polynomial ℚ)
    (hdeg : ∀ k > 4, p.coeff k = 0) (h0 : p.coeff 0 = 0)
    (h1 : p.eval 1 = 0) (hm1 : p.eval (-1) = 0) (h2 : p.eval 2 = 0) (hm2 : p.eval (-2) = 0) :
    p = 0 := by
  have heval : ∀ x : ℚ, p.eval x =
      p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 + p.coeff 4 * x ^ 4 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := 5)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0,
                 zero_mul, pow_one]
    · by_cases hp : p = 0
      · subst hp; simp
      · rw [Polynomial.natDegree_lt_iff_degree_lt hp, Polynomial.degree_lt_iff_coeff_zero]
        intro k hk; exact hdeg k (by omega)
  have e1 := heval 1; rw [h1] at e1
  have em1 := heval (-1); rw [hm1] at em1
  have e2 := heval 2; rw [h2] at e2
  have em2 := heval (-2); rw [hm2] at em2
  have c1 : p.coeff 1 = 0 := by linarith
  have c2 : p.coeff 2 = 0 := by linarith
  have c3 : p.coeff 3 = 0 := by linarith
  have c4 : p.coeff 4 = 0 := by linarith
  ext k
  rw [Polynomial.coeff_zero]
  match k with
  | 0 => exact h0
  | 1 => exact c1
  | 2 => exact c2
  | 3 => exact c3
  | 4 => exact c4
  | k + 5 => exact hdeg (k + 5) (by omega)

/-- Weighted degree predicate: every monomial `(m, p(ħ))` of `A : WeylA2Formal ℚ` satisfies
    `m.cp + m.dz + deg(p) ≤ W` (i.e. `p.coeff k = 0` whenever `m.cp + m.dz + k > W`). -/
def WeightedDegLe (W : ℕ) (A : WeylA2Formal ℚ) : Prop :=
  ∀ (m : PolyMonom4) (k : ℕ), m.cp + m.dz + k > W → (A.coeff m).coeff k = 0

private lemma weightedDegLe_zero (W : ℕ) : WeightedDegLe W 0 := by
  intro m k _; simp [WeylA2Param.coeff_zero]

private lemma weightedDegLe_add {W : ℕ} {A B : WeylA2Formal ℚ}
    (hA : WeightedDegLe W A) (hB : WeightedDegLe W B) : WeightedDegLe W (A + B) := by
  intro m k hk
  rw [WeylA2Param.coeff_add, Polynomial.coeff_add, hA m k hk, hB m k hk, add_zero]

private lemma weightedDegLe_sub {W : ℕ} {A B : WeylA2Formal ℚ}
    (hA : WeightedDegLe W A) (hB : WeightedDegLe W B) : WeightedDegLe W (A - B) := by
  intro m k hk
  rw [WeylA2Param.coeff_sub, Polynomial.coeff_sub, hA m k hk, hB m k hk, sub_zero]

private lemma weightedDegLe_single {W : ℕ} (m : PolyMonom4) (p : Polynomial ℚ)
    (hp : ∀ k, m.cp + m.dz + k > W → p.coeff k = 0) :
    WeightedDegLe W (WeylA2Param.single m p) := by
  intro m' k hk
  rw [WeylA2Param.coeff_single]
  split_ifs with h
  · subst h; exact hp k hk
  · simp

private lemma weightedDegLe_mul {W₁ W₂ : ℕ} {A B : WeylA2Formal ℚ}
    (hA : WeightedDegLe W₁ A) (hB : WeightedDegLe W₂ B) :
    WeightedDegLe (W₁ + W₂) (A * B) := by
  have hsingle : ∀ (m₁ m₂ : PolyMonom4) (p₁ p₂ : Polynomial ℚ),
      (∀ k, m₁.cp + m₁.dz + k > W₁ → p₁.coeff k = 0) →
      (∀ k, m₂.cp + m₂.dz + k > W₂ → p₂.coeff k = 0) →
      WeightedDegLe (W₁ + W₂) (WeylA2Param.single (ħ := Polynomial.X) m₁ p₁ *
        WeylA2Param.single m₂ p₂) := by
    intro m₁ m₂ p₁ p₂ hp₁ hp₂ m k hk
    have hmul : WeylA2Param.single (ħ := Polynomial.X) m₁ p₁ * WeylA2Param.single m₂ p₂ =
        (p₁ * p₂) • WeylA2Param.mulMonom Polynomial.X m₁ m₂ := by
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, map_smul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2InvXParam.single_mul_single]
      congr 1
      -- Use embedInvX on mulMonom
      unfold WeylA2Param.mulMonom WeylA2InvXParam.mulMonom
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hle : j ≤ m₂.ax ∧ l ≤ m₂.bq
      · rw [WeylA2Param.embedInvX_single]
        congr 1
        unfold PolyMonom4.toMonom4 PolyMonom4.shift Monom4.shift
        simp only [Monom4.mk.injEq, and_true]
        omega
      · push Not at hle
        have hzero : WeylA2InvXParam.pbwCoeff m₁.toMonom4 m₂.toMonom4 j l = 0 := by
          unfold WeylA2InvXParam.pbwCoeff PolyMonom4.toMonom4
          by_cases hj : j ≤ m₂.ax
          · have hl : m₂.bq < l := hle hj
            rw [fallingFact_nat_eq_zero_of_lt m₂.bq l hl]; simp
          · rw [fallingFact_nat_eq_zero_of_lt m₂.ax j (by omega)]; simp
        have hzero' : WeylA2Param.pbwCoeff m₁ m₂ j l = 0 := hzero
        simp [hzero, hzero']
    rw [hmul]
    unfold WeylA2Param.mulMonom
    rw [Finset.smul_sum, WeylA2Param.coeff_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.smul_sum, WeylA2Param.coeff_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hj_le : j ≤ m₁.cp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hl_le : l ≤ m₁.dz := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [WeylA2Param.smul_single, WeylA2Param.coeff_single]
    split_ifs with heq
    · subst heq
      have hcd : (PolyMonom4.shift m₁ m₂ j l).cp + (PolyMonom4.shift m₁ m₂ j l).dz =
          (m₁.cp - j + m₂.cp) + (m₁.dz - l + m₂.dz) := rfl
      rw [hcd] at hk
      rw [mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ j l : ℤ) : Polynomial ℚ), ← mul_assoc,
          Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X_pow']
      split_ifs with hkl
      · rw [Polynomial.coeff_mul]
        have hsum0 : ∑ x ∈ Finset.antidiagonal (k - (j + l)), p₁.coeff x.1 * p₂.coeff x.2 = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_antidiagonal] at hx
          by_cases h1 : m₁.cp + m₁.dz + x.1 > W₁
          · rw [hp₁ x.1 h1, zero_mul]
          · have h2 : m₂.cp + m₂.dz + x.2 > W₂ := by omega
            rw [hp₂ x.2 h2, mul_zero]
        rw [hsum0, zero_mul]
      · simp
    · simp
  intro m k hk
  rw [WeylA2Param.eq_sum_single A, WeylA2Param.eq_sum_single B]
  unfold Finsupp.sum
  rw [Finset.sum_mul, WeylA2Param.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  rw [Finset.mul_sum, WeylA2Param.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m₂ _ => ?_
  exact hsingle m₁ m₂ (A.toFinsupp m₁) (B.toFinsupp m₂)
    (fun r hr => hA m₁ r hr) (fun r hr => hB m₂ r hr) m k hk

private lemma weightedDegLe_mvToWeylFormal (P : MvPolynomial (Fin 2) ℤ) :
    WeightedDegLe 0 (mvToWeylFormal_Q P) := by
  change WeightedDegLe 0 (P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ (Polynomial.C (c : ℚ)))
  unfold Finsupp.sum
  intro m k hk
  rw [WeylA2Param.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun u _ => ?_
  exact weightedDegLe_single ⟨u 0, u 1, 0, 0⟩ (Polynomial.C ((P.coeff u : ℤ) : ℚ))
    (fun r hr => by
      have hr0 : r ≠ 0 := by dsimp at hr; omega
      rw [Polynomial.coeff_C, ite_eq_right hr0]) m k hk

private lemma weightedDegLe_FormalQuadOp (D : ℤ) (op : FormalQuadOp) :
    WeightedDegLe 2 (op.toWeylFormal_Q D) := by
  have hP : WeightedDegLe 1 (WeylA2Param.P : WeylA2Formal ℚ) :=
    weightedDegLe_single ⟨0, 0, 1, 0⟩ 1 (fun k hk => by
      have hk0 : k ≠ 0 := by dsimp at hk; omega
      simp [Polynomial.coeff_one, hk0])
  have hZ : WeightedDegLe 1 (WeylA2Param.Z : WeylA2Formal ℚ) :=
    weightedDegLe_single ⟨0, 0, 0, 1⟩ 1 (fun k hk => by
      have hk0 : k ≠ 0 := by dsimp at hk; omega
      simp [Polynomial.coeff_one, hk0])
  have hC : ∀ c : ℚ, WeightedDegLe 0 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C c)) :=
    fun c => weightedDegLe_single PolyMonom4.one (Polynomial.C c) (fun k hk => by
      have hk0 : k ≠ 0 := by dsimp [PolyMonom4.one] at hk; omega
      simp [Polynomial.coeff_C, hk0])
  have hX : WeightedDegLe 1 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X) :=
    weightedDegLe_single PolyMonom4.one Polynomial.X (fun k hk => by
      have hk1 : (1 : ℕ) ≠ k := by dsimp [PolyMonom4.one] at hk; omega
      rw [Polynomial.coeff_X, ite_eq_right hk1])
  have hX2 : WeightedDegLe 2 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.X ^ 2)) :=
    weightedDegLe_single PolyMonom4.one (Polynomial.X ^ 2) (fun k hk => by
      have hk2 : k ≠ 2 := by dsimp [PolyMonom4.one] at hk; omega
      simp [Polynomial.coeff_X_pow, hk2])
  have hmono : ∀ {W₁ W₂ : ℕ} {A : WeylA2Formal ℚ}, W₁ ≤ W₂ → WeightedDegLe W₁ A → WeightedDegLe W₂ A :=
    fun hle hA m k hk => hA m k (by omega)
  unfold FormalQuadOp.toWeylFormal_Q
  refine hmono (W₁ := 0 + 2) (W₂ := 2) (by decide) (weightedDegLe_mul (hC _) ?_)
  refine weightedDegLe_add (weightedDegLe_add (weightedDegLe_add (weightedDegLe_add (weightedDegLe_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact hmono (W₁ := 0 + (1 + 1)) (W₂ := 2) (by decide) (weightedDegLe_mul (weightedDegLe_mvToWeylFormal _) (weightedDegLe_mul hP hP))
  · exact hmono (W₁ := 0 + (1 + 1)) (W₂ := 2) (by decide) (weightedDegLe_mul (weightedDegLe_mvToWeylFormal _) (weightedDegLe_mul hP hZ))
  · exact hmono (W₁ := 0 + (1 + 1)) (W₂ := 2) (by decide) (weightedDegLe_mul (weightedDegLe_mvToWeylFormal _) (weightedDegLe_mul hZ hZ))
  · exact hmono (W₁ := 1 + 1) (W₂ := 2) (by decide) (weightedDegLe_mul
      (weightedDegLe_add (hmono (W₁ := 0) (W₂ := 1) (by decide) (weightedDegLe_mvToWeylFormal _))
        (hmono (W₁ := 1 + 0) (W₂ := 1) (by decide) (weightedDegLe_mul hX (weightedDegLe_mvToWeylFormal _)))) hP)
  · exact hmono (W₁ := 1 + 1) (W₂ := 2) (by decide) (weightedDegLe_mul
      (weightedDegLe_add (hmono (W₁ := 0) (W₂ := 1) (by decide) (weightedDegLe_mvToWeylFormal _))
        (hmono (W₁ := 1 + 0) (W₂ := 1) (by decide) (weightedDegLe_mul hX (weightedDegLe_mvToWeylFormal _)))) hZ)
  · exact weightedDegLe_add (weightedDegLe_add
      (hmono (W₁ := 0) (W₂ := 2) (by decide) (weightedDegLe_mvToWeylFormal _))
      (hmono (W₁ := 1 + 0) (W₂ := 2) (by decide) (weightedDegLe_mul hX (weightedDegLe_mvToWeylFormal _))))
      (hmono (W₁ := 2 + 0) (W₂ := 2) (by decide) (weightedDegLe_mul hX2 (weightedDegLe_mvToWeylFormal _)))

/-- `WeylA2Param R 0` is commutative! -/
lemma weylA2Param_zero_comm {R : Type*} [CommRing R] (A B : WeylA2Param R 0) :
    A * B = B * A := by
  have hsingle : ∀ (m₁ m₂ : PolyMonom4) (r₁ r₂ : R),
      WeylA2Param.single (ħ := (0 : R)) m₁ r₁ * WeylA2Param.single m₂ r₂ =
      WeylA2Param.single ⟨m₁.ax + m₂.ax, m₁.bq + m₂.bq, m₁.cp + m₂.cp, m₁.dz + m₂.dz⟩ (r₁ * r₂) := by
    intro m₁ m₂ r₁ r₂
    apply WeylA2Param.embedInvX_injective
    rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
        WeylA2Param.embedInvX_single, WeylA2InvXParam.single_mul_single]
    unfold WeylA2InvXParam.mulMonom
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · unfold WeylA2InvXParam.pbwCoeff Monom4.shift PolyMonom4.toMonom4
        simp [WeylA2InvXParam.smul_single]
      · intro l _ hl
        have h0 : (0 : R) ^ (0 + l) = 0 := zero_pow (by omega)
        rw [h0, mul_zero, WeylA2InvXParam.single_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      have h0 : (0 : R) ^ (k + l) = 0 := zero_pow (by omega)
      rw [h0, mul_zero, WeylA2InvXParam.single_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  conv_lhs => rw [WeylA2Param.eq_sum_single A, WeylA2Param.eq_sum_single B]
  conv_rhs => rw [WeylA2Param.eq_sum_single A, WeylA2Param.eq_sum_single B]
  unfold Finsupp.sum
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  rw [hsingle, hsingle, mul_comm (A.toFinsupp m₁)]
  congr 1
  exact PolyMonom4.ext (Nat.add_comm _ _) (Nat.add_comm _ _) (Nat.add_comm _ _) (Nat.add_comm _ _)

/-- **4-Point Formal-`ħ` Commutator Theorem:**
    If `A, B : FormalQuadOp` satisfy `[A(h), B(h)] = ω * h * DA * DB` in `WeylA2Param ℤ h`
    at `h ∈ {1, -1, 2, -2}` (with `DA ≠ 0, DB ≠ 0`), then in `WeylA2Formal ℚ = A₂(ℚ[ħ])`:
    `[A.toWeylFormal_Q DA, B.toWeylFormal_Q DB] = algebraMap (Polynomial ℚ) _ (C ω * X)`. -/
theorem formalQuadOp_comm_formal_Q {A B : FormalQuadOp} {DA DB ω : ℤ}
    (hDA : (DA : ℚ) ≠ 0) (hDB : (DB : ℚ) ≠ 0)
    (h_eval : ∀ h : ℤ, h = 1 ∨ h = -1 ∨ h = 2 ∨ h = -2 →
      (A.toMv h).toWeyl h * (B.toMv h).toWeyl h - (B.toMv h).toWeyl h * (A.toMv h).toWeyl h =
      algebraMap ℤ _ (ω * h * DA * DB)) :
    A.toWeylFormal_Q DA * B.toWeylFormal_Q DB - B.toWeylFormal_Q DB * A.toWeylFormal_Q DA =
    algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C (ω : ℚ) * Polynomial.X) := by
  set F : WeylA2Formal ℚ :=
    A.toWeylFormal_Q DA * B.toWeylFormal_Q DB - B.toWeylFormal_Q DB * A.toWeylFormal_Q DA -
    algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C (ω : ℚ) * Polynomial.X)
  suffices hF : F = 0 from sub_eq_zero.mp hF
  -- Weighted degree of F is ≤ 4
  have hW : WeightedDegLe 4 F := by
    have hAB := weightedDegLe_mul (weightedDegLe_FormalQuadOp DA A) (weightedDegLe_FormalQuadOp DB B)
    have hBA := weightedDegLe_mul (weightedDegLe_FormalQuadOp DB B) (weightedDegLe_FormalQuadOp DA A)
    have hT : WeightedDegLe 4 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ)
        (Polynomial.C (ω : ℚ) * Polynomial.X)) :=
      weightedDegLe_single PolyMonom4.one (Polynomial.C (ω : ℚ) * Polynomial.X) (fun k hk => by
        have hk1 : (1 : ℕ) ≠ k := by dsimp [PolyMonom4.one] at hk; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right hk1, mul_zero])
    exact weightedDegLe_sub (weightedDegLe_sub hAB hBA) hT
  have hev_alg : ∀ (r : ℚ) (p : Polynomial ℚ),
      evalFormalAt r (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) p) =
      algebraMap ℚ (WeylA2Param ℚ r) (p.eval r) := fun r p => by
    change WeylA2Param.mapBaseHom (Polynomial.evalRingHom r) _ (WeylA2Param.single PolyMonom4.one p) =
      WeylA2Param.single PolyMonom4.one (p.eval r)
    rw [WeylA2Param.mapBaseHom_single]; rfl
  -- F evaluates to 0 at ħ = 0 (since WeylA2Param ℚ 0 is commutative)
  have hev0 : evalFormalAt 0 F = 0 := by
    simp only [F, map_sub, map_mul, hev_alg]
    have hcomm := weylA2Param_zero_comm
      (evalFormalAt 0 (A.toWeylFormal_Q DA)) (evalFormalAt 0 (B.toWeylFormal_Q DB))
    rw [hcomm, sub_self, zero_sub, neg_eq_zero]
    simp
  -- F evaluates to 0 at h ∈ {1, -1, 2, -2}
  have hev_h : ∀ h : ℤ, h = 1 ∨ h = -1 ∨ h = 2 ∨ h = -2 → evalFormalAt (h : ℚ) F = 0 := by
    intro h hh
    simp only [F, map_sub, map_mul, FormalQuadOp.evalFormalAt_toWeylFormal_Q, hev_alg]
    set sA := algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) ((1 : ℚ) / (DA : ℚ))
    set sB := algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) ((1 : ℚ) / (DB : ℚ))
    set a := castWeylIntToQ h ((A.toMv h).toWeyl h)
    set b := castWeylIntToQ h ((B.toMv h).toWeyl h)
    have hcomm_ab : a * b - b * a = algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) ((ω * h * DA * DB : ℤ) : ℚ) := by
      have hc := congrArg (castWeylIntToQ h) (h_eval h hh)
      rw [map_sub, map_mul, map_mul] at hc
      rw [hc]
      change WeylA2Param.mapBaseHom (Int.castRingHom ℚ) _ (WeylA2Param.single PolyMonom4.one _) =
        WeylA2Param.single PolyMonom4.one _
      rw [WeylA2Param.mapBaseHom_single]; rfl
    have hpull : sA * a * (sB * b) - sB * b * (sA * a) = (sA * sB) * (a * b - b * a) := by
      have c1 : a * sB = sB * a := (Algebra.commutes _ _).symm
      have c2 : b * sA = sA * b := (Algebra.commutes _ _).symm
      have c3 : sB * sA = sA * sB := by
        simp only [sA, sB, ← map_mul]; congr 1; ring
      calc sA * a * (sB * b) - sB * b * (sA * a)
          = sA * (a * sB) * b - sB * (b * sA) * a := by simp only [mul_assoc]
        _ = (sA * sB) * (a * b) - (sB * sA) * (b * a) := by rw [c1, c2]; simp only [mul_assoc]
        _ = (sA * sB) * (a * b - b * a) := by rw [c3, mul_sub]
    rw [hpull, hcomm_ab]
    simp only [sA, sB, Polynomial.eval_C, Polynomial.eval_X, ← map_mul, ← map_sub]
    have hval : (1 / (DA : ℚ) * (1 / (DB : ℚ)) * ((ω * h * DA * DB : ℤ) : ℚ) - (ω : ℚ) * (h : ℚ)) = 0 := by
      push_cast
      have h1 : (1 / (DA : ℚ)) * (DA : ℚ) = 1 := one_div_mul_cancel hDA
      have h2 : (1 / (DB : ℚ)) * (DB : ℚ) = 1 := one_div_mul_cancel hDB
      calc 1 / (DA : ℚ) * (1 / (DB : ℚ)) * ((ω : ℚ) * (h : ℚ) * (DA : ℚ) * (DB : ℚ)) - (ω : ℚ) * (h : ℚ)
          = ((1 / (DA : ℚ)) * (DA : ℚ)) * ((1 / (DB : ℚ)) * (DB : ℚ)) * ((ω : ℚ) * (h : ℚ)) - (ω : ℚ) * (h : ℚ) := by ring
        _ = 0 := by rw [h1, h2]; ring
    rw [hval, map_zero]
  -- Now apply 4-point Vandermonde uniqueness coefficient-wise on every monomial m
  apply WeylA2Param.ext
  intro m
  change F.coeff m = 0
  have hcoeff_eval : ∀ r : ℚ, (evalFormalAt r F).coeff m = (F.coeff m).eval r := by
    intro r
    change (F.toFinsupp.mapRange (Polynomial.evalRingHom r) (map_zero _) m) = (F.toFinsupp m).eval r
    rw [Finsupp.mapRange_apply]; rfl
  apply poly_eq_zero_of_eval_four (F.coeff m)
  · intro k hk; exact hW m k (by omega)
  · have := hcoeff_eval 0; rw [hev0, WeylA2Param.coeff_zero, ← Polynomial.coeff_zero_eq_eval_zero] at this
    exact this.symm
  · have := hcoeff_eval 1; rw [show (1 : ℚ) = ((1 : ℤ) : ℚ) by norm_num,
      hev_h 1 (Or.inl rfl), WeylA2Param.coeff_zero] at this; exact this.symm
  · have := hcoeff_eval (-1); rw [show (-1 : ℚ) = ((-1 : ℤ) : ℚ) by norm_num,
      hev_h (-1) (Or.inr (Or.inl rfl)), WeylA2Param.coeff_zero] at this; exact this.symm
  · have := hcoeff_eval 2; rw [show (2 : ℚ) = ((2 : ℤ) : ℚ) by norm_num,
      hev_h 2 (Or.inr (Or.inr (Or.inl rfl))), WeylA2Param.coeff_zero] at this; exact this.symm
  · have := hcoeff_eval (-2); rw [show (-2 : ℚ) = ((-2 : ℤ) : ℚ) by norm_num,
      hev_h (-2) (Or.inr (Or.inr (Or.inr rfl))), WeylA2Param.coeff_zero] at this; exact this.symm

/-- Direct specialization of a formal-`ħ` commutator to canonical `WeylA2 ℚ` (`ħ = 1`). -/
theorem formalQuadOp_comm_canonical_Q {A B : FormalQuadOp} {DA DB ω : ℤ}
    (hform : A.toWeylFormal_Q DA * B.toWeylFormal_Q DB - B.toWeylFormal_Q DB * A.toWeylFormal_Q DA =
      algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C (ω : ℚ) * Polynomial.X)) :
    A.toWeyl_Q DA * B.toWeyl_Q DB - B.toWeyl_Q DB * A.toWeyl_Q DA = algebraMap ℚ (WeylA2 ℚ) (ω : ℚ) := by
  have h := congrArg (evalFormalAt 1) hform
  rw [map_sub, map_mul, map_mul] at h
  change A.toWeyl_Q DA * B.toWeyl_Q DB - B.toWeyl_Q DB * A.toWeyl_Q DA = _ at h
  rw [h]
  change WeylA2Param.mapBaseHom (Polynomial.evalRingHom (1 : ℚ)) _
    (WeylA2Param.single PolyMonom4.one (Polynomial.C (ω : ℚ) * Polynomial.X)) =
    WeylA2Param.single PolyMonom4.one (ω : ℚ)
  rw [WeylA2Param.mapBaseHom_single]
  simp

end FormalEmbedding

/-! ### Section 5: Localized Involution `tildeTau` & `QuadOp` Invariance in `WeylA2InvX ℚ` -/

noncomputable section TildeTauBridge

/-- Embed `MvPolynomial (Fin 2) ℤ` into `WeylA2InvX ℚ = A₂(ℚ)[x⁻¹]`. -/
def mvToWeylInvX_Q : MvPolynomial (Fin 2) ℤ →+* WeylA2InvX ℚ :=
  (WeylA2Param.embedInvX.toRingHom.comp (castWeylIntToQ 1)).comp (mvToWeyl 1)

@[simp] lemma mvToWeylInvX_Q_C (c : ℤ) :
    mvToWeylInvX_Q (MvPolynomial.C c) = algebraMap ℚ (WeylA2InvX ℚ) (c : ℚ) := by
  change WeylA2Param.embedInvX (castWeylIntToQ 1 (mvToWeyl 1 (MvPolynomial.C c))) = _
  rw [mvToWeyl_C]
  change WeylA2Param.embedInvX (WeylA2Param.mapBaseHom (Int.castRingHom ℚ) _
    (WeylA2Param.single PolyMonom4.one c)) = WeylA2InvXParam.single Monom4.one (c : ℚ)
  rw [WeylA2Param.mapBaseHom_single, WeylA2Param.embedInvX_single]
  rfl

@[simp] lemma mvToWeylInvX_Q_X0 :
    mvToWeylInvX_Q (MvPolynomial.X 0) = WeylA2InvXParam.X := by
  simp [mvToWeylInvX_Q, castWeylIntToQ, WeylA2Param.X, WeylA2InvXParam.X, PolyMonom4.toMonom4]

@[simp] lemma mvToWeylInvX_Q_X1 :
    mvToWeylInvX_Q (MvPolynomial.X 1) = WeylA2InvXParam.Q := by
  simp [mvToWeylInvX_Q, castWeylIntToQ, WeylA2Param.Q, WeylA2InvXParam.Q, PolyMonom4.toMonom4]

lemma P_mul_mvToWeylInvX (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.P : WeylA2InvX ℚ) * mvToWeylInvX_Q f =
    mvToWeylInvX_Q f * WeylA2InvXParam.P + mvToWeylInvX_Q (mvDeriv 0 f) := by
  have h := congrArg (WeylA2Param.embedInvX.toRingHom.comp (castWeylIntToQ 1)) (P_mul_mvToWeyl 1 f)
  have hP : (WeylA2Param.embedInvX.toRingHom.comp (castWeylIntToQ 1)) WeylA2Param.P =
      (WeylA2InvXParam.P : WeylA2InvX ℚ) := by
    simp [castWeylIntToQ, WeylA2Param.P, WeylA2InvXParam.P, PolyMonom4.toMonom4]
  simp only [map_mul, map_add, hP, map_one, one_mul] at h
  exact h

lemma Z_mul_mvToWeylInvX (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Z : WeylA2InvX ℚ) * mvToWeylInvX_Q f =
    mvToWeylInvX_Q f * WeylA2InvXParam.Z + mvToWeylInvX_Q (mvDeriv 1 f) := by
  have h := congrArg (WeylA2Param.embedInvX.toRingHom.comp (castWeylIntToQ 1)) (Z_mul_mvToWeyl 1 f)
  have hZ : (WeylA2Param.embedInvX.toRingHom.comp (castWeylIntToQ 1)) WeylA2Param.Z =
      (WeylA2InvXParam.Z : WeylA2InvX ℚ) := by
    simp [castWeylIntToQ, WeylA2Param.Z, WeylA2InvXParam.Z, PolyMonom4.toMonom4]
  simp only [map_mul, map_add, hZ, map_one, one_mul] at h
  exact h

lemma X_comm_mvToWeylInvX (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.X : WeylA2InvX ℚ) * mvToWeylInvX_Q f =
    mvToWeylInvX_Q f * WeylA2InvXParam.X := by
  rw [← mvToWeylInvX_Q_X0, ← map_mul, ← map_mul, mul_comm]

lemma Xinv_comm_mvToWeylInvX (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) * mvToWeylInvX_Q f =
    mvToWeylInvX_Q f * WeylA2InvXParam.Xinv := by
  have hX := X_comm_mvToWeylInvX f
  calc WeylA2InvXParam.Xinv * mvToWeylInvX_Q f
      = WeylA2InvXParam.Xinv * mvToWeylInvX_Q f * (WeylA2InvXParam.X * WeylA2InvXParam.Xinv) := by
          rw [WeylA2InvXParam.X_mul_Xinv, mul_one]
    _ = WeylA2InvXParam.Xinv * (mvToWeylInvX_Q f * WeylA2InvXParam.X) * WeylA2InvXParam.Xinv := by
          simp only [mul_assoc]
    _ = (WeylA2InvXParam.Xinv * WeylA2InvXParam.X) * mvToWeylInvX_Q f * WeylA2InvXParam.Xinv := by
          rw [← hX]; simp only [mul_assoc]
    _ = mvToWeylInvX_Q f * WeylA2InvXParam.Xinv := by rw [WeylA2InvXParam.Xinv_mul_X, one_mul]

lemma Q_comm_mvToWeylInvX (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Q : WeylA2InvX ℚ) * mvToWeylInvX_Q f =
    mvToWeylInvX_Q f * WeylA2InvXParam.Q := by
  rw [← mvToWeylInvX_Q_X1, ← map_mul, ← map_mul, mul_comm]

lemma X_mul_Xinv_comm :
    (WeylA2InvXParam.X : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv = 1 ∧
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) * WeylA2InvXParam.X = 1 :=
  ⟨WeylA2InvXParam.X_mul_Xinv, WeylA2InvXParam.Xinv_mul_X⟩

lemma X_pow_mul_Xinv_pow (n : ℕ) :
    (WeylA2InvXParam.X : WeylA2InvX ℚ) ^ n * WeylA2InvXParam.Xinv ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc WeylA2InvXParam.X,
          WeylA2InvXParam.X_mul_Xinv, one_mul, ih]

lemma Xinv_pow_mul_X_pow (n : ℕ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n * WeylA2InvXParam.X ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc WeylA2InvXParam.Xinv,
          WeylA2InvXParam.Xinv_mul_X, one_mul, ih]

lemma P_mul_Xinv :
    (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv =
    WeylA2InvXParam.Xinv * WeylA2InvXParam.P - WeylA2InvXParam.Xinv * WeylA2InvXParam.Xinv := by
  have hPX : (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.X =
      WeylA2InvXParam.X * WeylA2InvXParam.P + 1 := by
    have := WeylA2InvXParam.bracket_P_X (R := ℚ) (ħ := (1 : ℚ))
    rw [map_one] at this; exact sub_eq_iff_eq_add'.mp this
  have hXP : (WeylA2InvXParam.X : WeylA2InvX ℚ) * WeylA2InvXParam.P =
      WeylA2InvXParam.P * WeylA2InvXParam.X - 1 := eq_sub_of_add_eq hPX.symm
  calc (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv
      = (WeylA2InvXParam.Xinv * WeylA2InvXParam.X) * WeylA2InvXParam.P * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.Xinv_mul_X, one_mul]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.X * WeylA2InvXParam.P) * WeylA2InvXParam.Xinv := by
          simp only [mul_assoc]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.P * WeylA2InvXParam.X - 1) * WeylA2InvXParam.Xinv := by
          rw [hXP]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.P * (WeylA2InvXParam.X * WeylA2InvXParam.Xinv) -
          WeylA2InvXParam.Xinv * WeylA2InvXParam.Xinv := by
          simp only [mul_sub, sub_mul, mul_one, mul_assoc]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.P - WeylA2InvXParam.Xinv * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.X_mul_Xinv, mul_one]

lemma P_mul_Xinv_pow (n : ℕ) :
    (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv ^ n =
    WeylA2InvXParam.Xinv ^ n * WeylA2InvXParam.P -
      algebraMap ℚ (WeylA2InvX ℚ) (n : ℚ) * WeylA2InvXParam.Xinv ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, sub_mul, mul_assoc, P_mul_Xinv, mul_sub]
      simp only [← mul_assoc, ← pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_one,
                 add_mul, one_mul]
      have hc : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ (n + 1) * WeylA2InvXParam.Xinv =
          WeylA2InvXParam.Xinv ^ (n + 2) := (pow_succ _ _).symm
      rw [mul_assoc (algebraMap ℚ (WeylA2InvX ℚ) (n : ℚ)), hc]
      abel

lemma Z_comm_Xinv :
    (WeylA2InvXParam.Z : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv =
    WeylA2InvXParam.Xinv * WeylA2InvXParam.Z := by
  calc WeylA2InvXParam.Z * WeylA2InvXParam.Xinv
      = (WeylA2InvXParam.Xinv * WeylA2InvXParam.X) * WeylA2InvXParam.Z * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.Xinv_mul_X, one_mul]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.X * WeylA2InvXParam.Z) * WeylA2InvXParam.Xinv := by
          simp only [mul_assoc]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.Z * WeylA2InvXParam.X) * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.comm_Z_X]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.Z * (WeylA2InvXParam.X * WeylA2InvXParam.Xinv) := by
          simp only [mul_assoc]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.Z := by rw [WeylA2InvXParam.X_mul_Xinv, mul_one]

lemma Z_comm_Xinv_pow (n : ℕ) :
    (WeylA2InvXParam.Z : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv ^ n =
    WeylA2InvXParam.Xinv ^ n * WeylA2InvXParam.Z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, Z_comm_Xinv, ← mul_assoc]

lemma Q_comm_Xinv :
    (WeylA2InvXParam.Q : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv =
    WeylA2InvXParam.Xinv * WeylA2InvXParam.Q := by
  calc WeylA2InvXParam.Q * WeylA2InvXParam.Xinv
      = (WeylA2InvXParam.Xinv * WeylA2InvXParam.X) * WeylA2InvXParam.Q * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.Xinv_mul_X, one_mul]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.X * WeylA2InvXParam.Q) * WeylA2InvXParam.Xinv := by
          simp only [mul_assoc]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.Q * WeylA2InvXParam.X) * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.comm_X_Q]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.Q * (WeylA2InvXParam.X * WeylA2InvXParam.Xinv) := by
          simp only [mul_assoc]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.Q := by rw [WeylA2InvXParam.X_mul_Xinv, mul_one]

lemma Q_comm_Xinv_pow (n : ℕ) :
    (WeylA2InvXParam.Q : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv ^ n =
    WeylA2InvXParam.Xinv ^ n * WeylA2InvXParam.Q := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, Q_comm_Xinv, ← mul_assoc]

lemma Xinv_pow_comm_mvToWeylInvX (n : ℕ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n * mvToWeylInvX_Q f =
    mvToWeylInvX_Q f * WeylA2InvXParam.Xinv ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, mul_assoc, Xinv_comm_mvToWeylInvX, ← mul_assoc, ih, mul_assoc]

lemma P_mul_Xinv_pow_mv (n : ℕ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.P : WeylA2InvX ℚ) * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q f) =
    (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q f) * WeylA2InvXParam.P +
      WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q (mvDeriv 0 f) -
      algebraMap ℚ (WeylA2InvX ℚ) (n : ℚ) *
        (WeylA2InvXParam.Xinv ^ (n + 1) * mvToWeylInvX_Q f) := by
  rw [← mul_assoc, P_mul_Xinv_pow, sub_mul, mul_assoc, P_mul_mvToWeylInvX, mul_add]
  simp only [mul_assoc]

lemma Z_mul_Xinv_pow_mv (n : ℕ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Z : WeylA2InvX ℚ) * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q f) =
    (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q f) * WeylA2InvXParam.Z +
      WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q (mvDeriv 1 f) := by
  rw [← mul_assoc, Z_comm_Xinv_pow, mul_assoc, Z_mul_mvToWeylInvX, mul_add, ← mul_assoc]

lemma Xinv_pow_mul_X_pow_cancel {n k : ℕ} (hk : k ≤ n) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n * WeylA2InvXParam.X ^ k =
    WeylA2InvXParam.Xinv ^ (n - k) := by
  have hn : n = (n - k) + k := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hn, pow_add, mul_assoc, Xinv_pow_mul_X_pow, mul_one]

/-- Specification of the localized involution `tildeTau` on `A₂(ℚ)[x⁻¹]` via cleared
    polynomials `Ap_bp` (`D_tau * x^8 * Ap`) and `Az_bp` (`D_tau * x^6 * Az`). -/
structure TildeTauData where
  D_tau : ℤ
  Ap_bp : BPoly
  Az_bp : BPoly

namespace TildeTauData

def boundOk (td : TildeTauData) : Bool :=
  (td.D_tau ≠ 0) &&
  (td.D_tau.natAbs ≤ pow2_180) &&
  bpolySlotBoundOk td.Ap_bp 7 pow2_180 &&
  bpolySlotBoundOk td.Az_bp 6 pow2_180

def checkWeyl (Bx Bq : ℤ) (td : TildeTauData) : Bool :=
  let az  := bpolyEval Bx Bq td.Az_bp
  let azx := bpolyEval Bx Bq (bpolyDx td.Az_bp)
  let azq := bpolyEval Bx Bq (bpolyDq td.Az_bp)
  let apq := bpolyEval Bx Bq (bpolyDq td.Ap_bp)
  (Bx * Bx * azx - 6 * Bx * az + 2 * azq + apq == 0)

def checkInvol (Bx Bq : ℤ) (td : TildeTauData) : Bool :=
  let bx5 := intPowNat Bx 5
  let bx6 := Bx * bx5
  let az  := bpolyEval Bx Bq td.Az_bp
  let ap  := bpolyEval Bx Bq td.Ap_bp
  let t5_az := bpolyEvalT 5 Bx Bq td.Az_bp
  let t6_ap := bpolyEvalT 6 Bx Bq td.Ap_bp
  (bx5 * az + t5_az == 0) && (t6_ap - bx6 * ap - 2 * bx6 * az == 0)

/-- Computable 6-slot invariance check `tildeTau(op(ħ=1)) = op(ħ=1)` evaluated at `(Bx, Bq)`. -/
def checkFixesOp (Bx Bq : ℤ) (td : TildeTauData) (op : FormalQuadOp) : Bool :=
  let D  := td.D_tau
  let D2 := D * D
  let ap   := bpolyEval Bx Bq td.Ap_bp
  let apx  := bpolyEval Bx Bq (bpolyDx td.Ap_bp)
  let apq  := bpolyEval Bx Bq (bpolyDq td.Ap_bp)
  let az   := bpolyEval Bx Bq td.Az_bp
  let azx  := bpolyEval Bx Bq (bpolyDx td.Az_bp)
  let azq  := bpolyEval Bx Bq (bpolyDq td.Az_bp)
  let bx2  := Bx * Bx
  let bx4  := bx2 * bx2
  let bx6  := bx4 * bx2
  let bx7  := bx6 * Bx
  let bx8  := bx4 * bx4
  let bx9  := bx8 * Bx
  let bx10 := bx8 * bx2
  let bx16 := bx8 * bx8
  let bx22 := bx16 * bx6
  let bx24 := bx22 * bx2
  let bx26 := bx24 * bx2
  let bx30 := bx26 * bx4
  let bx32 := bx30 * bx2
  let bx38 := bx32 * bx6
  let a20 := bpolyEval Bx Bq op.c20
  let a11 := bpolyEval Bx Bq op.c11
  let a02 := bpolyEval Bx Bq op.c02
  let a10 := bpolyEval Bx Bq op.c10_0 + bpolyEval Bx Bq op.c10_1
  let a01 := bpolyEval Bx Bq op.c01_0 + bpolyEval Bx Bq op.c01_1
  let a00 := bpolyEval Bx Bq op.c00_0 + bpolyEval Bx Bq op.c00_1 + bpolyEval Bx Bq op.c00_2
  let ta20 := bpolyEvalT 22 Bx Bq op.c20
  let ta11 := bpolyEvalT 22 Bx Bq op.c11
  let ta02 := bpolyEvalT 22 Bx Bq op.c02
  let ta10 := bpolyEvalT 22 Bx Bq op.c10_0 + bpolyEvalT 22 Bx Bq op.c10_1
  let ta01 := bpolyEvalT 22 Bx Bq op.c01_0 + bpolyEvalT 22 Bx Bq op.c01_1
  let ta00 := bpolyEvalT 22 Bx Bq op.c00_0 + bpolyEvalT 22 Bx Bq op.c00_1 + bpolyEvalT 22 Bx Bq op.c00_2
  let c_tp2_1  := -D * (bx8 * apx - 8 * bx7 * ap) - 2 * D * bx6 * apq + ap * ap
  let c_tptz_1 := -D * (bx10 * azx - 6 * bx9 * az) - 2 * D * bx8 * azq + bx2 * ap * az
  let c_tz2_1  := D * bx10 * azq + bx4 * az * az
  let s20 := ta20 - bx22 * a20
  let s11 := 4 * ta20 - bx2 * ta11 - bx24 * a11
  let s02 := 4 * ta20 - 2 * bx2 * ta11 + bx4 * ta02 - bx26 * a02
  let s10 := -2 * ap * ta20 - bx2 * az * ta11 - D * bx8 * ta10 - D * bx30 * a10
  let s01 := (-4 * D * bx7 - 4 * ap) * ta20 + (bx2 * ap - 2 * bx2 * az) * ta11 +
             2 * bx4 * az * ta02 - 2 * D * bx8 * ta10 + D * bx10 * ta01 - D * bx32 * a01
  let s00 := c_tp2_1 * ta20 + c_tptz_1 * ta11 + c_tz2_1 * ta02 +
             D * bx8 * ap * ta10 + D * bx10 * az * ta01 + D2 * bx16 * ta00 - D2 * bx38 * a00
  (s20 == 0) && (s11 == 0) && (s02 == 0) && (s10 == 0) && (s01 == 0) && (s00 == 0)

noncomputable section

def Ap_mv (td : TildeTauData) : MvPolynomial (Fin 2) ℤ := bpolyToMv td.Ap_bp
def Az_mv (td : TildeTauData) : MvPolynomial (Fin 2) ℤ := bpolyToMv td.Az_bp

def invD (td : TildeTauData) : WeylA2InvX ℚ :=
  algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (td.D_tau : ℚ))

def Ap_el (td : TildeTauData) : WeylA2InvX ℚ :=
  td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q td.Ap_mv)

def Az_el (td : TildeTauData) : WeylA2InvX ℚ :=
  td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q td.Az_mv)

def tx : WeylA2InvX ℚ := -WeylA2InvXParam.X
def txinv : WeylA2InvX ℚ := -WeylA2InvXParam.Xinv
def tq : WeylA2InvX ℚ := WeylA2InvXParam.Q + algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv
def tp (td : TildeTauData) : WeylA2InvX ℚ :=
  -WeylA2InvXParam.P - algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) + td.Ap_el
def tz (td : TildeTauData) : WeylA2InvX ℚ := WeylA2InvXParam.Z + td.Az_el

-- Commutation helpers for Ap_el and Az_el
private lemma invD_comm (td : TildeTauData) (a : WeylA2InvX ℚ) :
    a * td.invD = td.invD * a := (Algebra.commutes _ _).symm

private lemma mul_invD_mul (td : TildeTauData) (a b : WeylA2InvX ℚ) :
    a * (td.invD * b) = td.invD * (a * b) := by
  rw [← mul_assoc, invD_comm, mul_assoc]

private lemma mul_alg_mul (c : ℚ) (a b : WeylA2InvX ℚ) :
    a * (algebraMap ℚ (WeylA2InvX ℚ) c * b) = algebraMap ℚ (WeylA2InvX ℚ) c * (a * b) := by
  rw [← mul_assoc, ← Algebra.commutes c a, mul_assoc]

private lemma invD_mul_invD_pull (td : TildeTauData) (a b : WeylA2InvX ℚ) :
    (td.invD * a) * (td.invD * b) = (td.invD * td.invD) * (a * b) := by
  calc (td.invD * a) * (td.invD * b)
      = td.invD * (a * td.invD) * b := by simp only [mul_assoc]
    _ = td.invD * (td.invD * a) * b := by rw [invD_comm]
    _ = (td.invD * td.invD) * (a * b) := by simp only [mul_assoc]

private lemma invX_term_comm (td : TildeTauData) (n : ℕ) (f : MvPolynomial (Fin 2) ℤ)
    (u : WeylA2InvX ℚ)
    (hXi : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) * u = u * WeylA2InvXParam.Xinv)
    (hf : mvToWeylInvX_Q f * u = u * mvToWeylInvX_Q f) :
    (td.invD * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q f)) * u =
    u * (td.invD * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q f)) := by
  have hpow : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n * u = u * WeylA2InvXParam.Xinv ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hXi, ← mul_assoc, ih, mul_assoc]
  calc td.invD * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q f) * u
      = td.invD * (WeylA2InvXParam.Xinv ^ n * (mvToWeylInvX_Q f * u)) := by simp only [mul_assoc]
    _ = td.invD * ((WeylA2InvXParam.Xinv ^ n * u) * mvToWeylInvX_Q f) := by rw [hf]; simp only [mul_assoc]
    _ = (td.invD * u) * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q f) := by rw [hpow]; simp only [mul_assoc]
    _ = u * (td.invD * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q f)) := by rw [← invD_comm]; simp only [mul_assoc]

private lemma Xinv_comm_X :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) * WeylA2InvXParam.X =
    WeylA2InvXParam.X * WeylA2InvXParam.Xinv := by
  rw [WeylA2InvXParam.Xinv_mul_X, WeylA2InvXParam.X_mul_Xinv]

private lemma Ap_el_comm_X (td : TildeTauData) :
    td.Ap_el * WeylA2InvXParam.X = WeylA2InvXParam.X * td.Ap_el :=
  invX_term_comm td 8 td.Ap_mv WeylA2InvXParam.X Xinv_comm_X (X_comm_mvToWeylInvX td.Ap_mv).symm

private lemma Az_el_comm_X (td : TildeTauData) :
    td.Az_el * WeylA2InvXParam.X = WeylA2InvXParam.X * td.Az_el :=
  invX_term_comm td 6 td.Az_mv WeylA2InvXParam.X Xinv_comm_X (X_comm_mvToWeylInvX td.Az_mv).symm

private lemma Ap_el_comm_Xinv (td : TildeTauData) :
    td.Ap_el * WeylA2InvXParam.Xinv = WeylA2InvXParam.Xinv * td.Ap_el :=
  invX_term_comm td 8 td.Ap_mv WeylA2InvXParam.Xinv rfl (Xinv_comm_mvToWeylInvX td.Ap_mv).symm

private lemma Az_el_comm_Xinv (td : TildeTauData) :
    td.Az_el * WeylA2InvXParam.Xinv = WeylA2InvXParam.Xinv * td.Az_el :=
  invX_term_comm td 6 td.Az_mv WeylA2InvXParam.Xinv rfl (Xinv_comm_mvToWeylInvX td.Az_mv).symm

private lemma Ap_el_comm_Q (td : TildeTauData) :
    td.Ap_el * WeylA2InvXParam.Q = WeylA2InvXParam.Q * td.Ap_el :=
  invX_term_comm td 8 td.Ap_mv WeylA2InvXParam.Q Q_comm_Xinv.symm (Q_comm_mvToWeylInvX td.Ap_mv).symm

private lemma Az_el_comm_Q (td : TildeTauData) :
    td.Az_el * WeylA2InvXParam.Q = WeylA2InvXParam.Q * td.Az_el :=
  invX_term_comm td 6 td.Az_mv WeylA2InvXParam.Q Q_comm_Xinv.symm (Q_comm_mvToWeylInvX td.Az_mv).symm

private lemma Ap_el_comm_Az_el (td : TildeTauData) : td.Ap_el * td.Az_el = td.Az_el * td.Ap_el := by
  unfold Ap_el Az_el
  have hpow : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 8 * WeylA2InvXParam.Xinv ^ 6 =
      WeylA2InvXParam.Xinv ^ 6 * WeylA2InvXParam.Xinv ^ 8 := by rw [← pow_add, ← pow_add, Nat.add_comm]
  have hmv : mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q td.Az_mv =
      mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q td.Ap_mv := by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [invD_mul_invD_pull, invD_mul_invD_pull]
  apply congrArg ((td.invD * td.invD) * ·)
  calc WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q td.Ap_mv * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q td.Az_mv)
      = (WeylA2InvXParam.Xinv ^ 8 * WeylA2InvXParam.Xinv ^ 6) * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q td.Az_mv) := by
          simp only [mul_assoc]; rw [← mul_assoc (mvToWeylInvX_Q td.Ap_mv), ← Xinv_pow_comm_mvToWeylInvX]
          simp only [mul_assoc]
    _ = (WeylA2InvXParam.Xinv ^ 6 * WeylA2InvXParam.Xinv ^ 8) * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q td.Ap_mv) := by
          rw [hpow, hmv]
    _ = WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q td.Az_mv * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q td.Ap_mv) := by
          simp only [mul_assoc]; rw [← mul_assoc (mvToWeylInvX_Q td.Az_mv), ← Xinv_pow_comm_mvToWeylInvX]
          simp only [mul_assoc]

/-- The 6 canonical Weyl relations for `(tx, tq, tp, tz)` follow from `boundOk` + `checkWeyl`. -/
theorem weylRelations_of_kron {td : TildeTauData}
    (hb : td.boundOk = true) (hw : td.checkWeyl KRON_BX KRON_BQ = true) :
    WeylA2InvXParam.WeylRelationsParam (1 : ℚ) tx tq td.tp td.tz := by
  unfold boundOk at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨_, _⟩, hAp_b⟩, hAz_b⟩
  have bAp := bpolySlotBoundOk_sound hAp_b
  have bAz := bpolySlotBoundOk_sound hAz_b
  -- Deduce the cleared polynomial identity `x^2 dx(Az) - 6 x Az + 2 dq(Az) + dq(Ap) = 0`
  set Wp : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.Az_mv -
    MvPolynomial.C 6 * (MvPolynomial.X 0 * td.Az_mv) +
    MvPolynomial.C 2 * mvDeriv 1 td.Az_mv +
    mvDeriv 1 td.Ap_mv
  have hWp : Wp = 0 := by
    apply mvPoly2_eq_zero_of_kron Wp
    · refine degQ_add_le (degQ_add_le (degQ_sub_le
        (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := KRON_DQ) (degQ_mvDeriv_le 0 bAz.1) (by decide)))
        (degQ_C_mul_le 6 (by
          have h1 := degQ_X0_pow_mul_le 1 (degQ_mono (D₂ := KRON_DQ) bAz.1 (by decide))
          simpa [Az_mv] using h1)))
        (degQ_C_mul_le 2 (degQ_mono (D₂ := KRON_DQ) (degQ_mvDeriv_le 1 bAz.1) (by decide))))
        (degQ_mono (D₂ := KRON_DQ) (degQ_mvDeriv_le 1 bAp.1) (by decide))
    · have l1 : l1Norm (MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.Az_mv) ≤ pow2_180 :=
        (l1Norm_X0_pow_mul_le 2 _).trans bAz.2.2.1
      have l2 : l1Norm (MvPolynomial.C 6 * (MvPolynomial.X 0 * td.Az_mv)) ≤ 6 * pow2_180 := by
        rw [l1Norm_C_mul]
        have hx : l1Norm (MvPolynomial.X 0 * td.Az_mv) ≤ pow2_180 := by
          have := l1Norm_X0_pow_mul_le 1 td.Az_mv; simpa using this.trans bAz.2.1
        exact Nat.mul_le_mul_left 6 hx
      have l3 : l1Norm (MvPolynomial.C 2 * mvDeriv 1 td.Az_mv) ≤ 2 * pow2_180 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 2 bAz.2.2.2.1
      have l4 : l1Norm (mvDeriv 1 td.Ap_mv) ≤ pow2_180 := bAp.2.2.2.1
      have hsub := l1Norm_sub_le (MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.Az_mv)
        (MvPolynomial.C 6 * (MvPolynomial.X 0 * td.Az_mv))
      have ha1 := l1Norm_add_le (MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.Az_mv -
        MvPolynomial.C 6 * (MvPolynomial.X 0 * td.Az_mv)) (MvPolynomial.C 2 * mvDeriv 1 td.Az_mv)
      have ha2 := l1Norm_add_le (MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.Az_mv -
        MvPolynomial.C 6 * (MvPolynomial.X 0 * td.Az_mv) +
        MvPolynomial.C 2 * mvDeriv 1 td.Az_mv) (mvDeriv 1 td.Ap_mv)
      have h10 : 10 * pow2_180 < KRON_M := pow2_180_mul_lt_KRON_M (by decide)
      dsimp only [Wp]; omega
    · unfold checkWeyl at hw
      rw [beq_iff_eq] at hw
      simp only [Wp, Ap_mv, Az_mv, map_add, map_sub, map_mul, MvPolynomial.eval_X,
                 MvPolynomial.eval_C, Matrix.cons_val_zero, sq]
      rw [← bpolyToMv_dx, ← bpolyToMv_dq, ← bpolyToMv_dq,
          ← bpolyEval_eq_eval, ← bpolyEval_eq_eval, ← bpolyEval_eq_eval, ← bpolyEval_eq_eval]
      linarith
  have hPX : (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.X -
      WeylA2InvXParam.X * WeylA2InvXParam.P = 1 := by
    simpa using WeylA2InvXParam.bracket_P_X (R := ℚ) (ħ := (1 : ℚ))
  have hZQ : (WeylA2InvXParam.Z : WeylA2InvX ℚ) * WeylA2InvXParam.Q -
      WeylA2InvXParam.Q * WeylA2InvXParam.Z = 1 := by
    simpa using WeylA2InvXParam.bracket_Z_Q (R := ℚ) (ħ := (1 : ℚ))
  refine
    { bracket_P_X := ?_
      bracket_Z_Q := ?_
      comm_X_Q := ?_
      comm_P_Z := ?_
      comm_P_Q := ?_
      comm_Z_X := ?_ }
  · -- [tp, tx] = 1
    unfold tp tx
    have hZ_X : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 2 * WeylA2InvXParam.Z * WeylA2InvXParam.X =
        WeylA2InvXParam.X * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) := by
      have hX2 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 2 * WeylA2InvXParam.X =
          WeylA2InvXParam.X * WeylA2InvXParam.Xinv ^ 2 := by
        rw [sq, mul_assoc, Xinv_comm_X, ← mul_assoc, Xinv_comm_X, mul_assoc]
      calc WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z * WeylA2InvXParam.X
          = WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z * WeylA2InvXParam.X) := mul_assoc _ _ _
        _ = (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.X) * WeylA2InvXParam.Z := by
            rw [WeylA2InvXParam.comm_Z_X]; simp only [mul_assoc]
        _ = WeylA2InvXParam.X * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) := by
            rw [hX2, mul_assoc]
    have hc2 : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
        WeylA2InvXParam.X =
        WeylA2InvXParam.X * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
          (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) := by
      rw [mul_assoc, hZ_X, ← mul_assoc, Algebra.commutes 2 WeylA2InvXParam.X, mul_assoc]
    simp only [map_one, mul_neg, neg_mul, sub_neg_eq_add, add_mul, mul_add, sub_mul, mul_sub, neg_neg]
    rw [hc2, td.Ap_el_comm_X, ← hPX]
    abel
  · -- [tz, tq] = 1
    unfold tz tq
    have hZ_2Xi : (WeylA2InvXParam.Z : WeylA2InvX ℚ) * (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) =
        (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) * WeylA2InvXParam.Z := by
      rw [← mul_assoc, ← Algebra.commutes 2 WeylA2InvXParam.Z, mul_assoc, Z_comm_Xinv, ← mul_assoc]
    have hAz_2Xi : td.Az_el * (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) =
        (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) * td.Az_el := by
      rw [← mul_assoc, ← Algebra.commutes 2 td.Az_el, mul_assoc, td.Az_el_comm_Xinv, ← mul_assoc]
    simp only [map_one, add_mul, mul_add]
    rw [hZ_2Xi, hAz_2Xi, td.Az_el_comm_Q, ← hZQ]
    abel
  · -- tx * tq = tq * tx
    unfold tx tq
    rw [neg_mul, mul_neg]
    apply congrArg Neg.neg
    rw [mul_add, add_mul, WeylA2InvXParam.comm_X_Q, mul_alg_mul, Xinv_comm_X.symm, mul_assoc]
  · -- tp * tz = tz * tp (follows from Wp = 0!)
    unfold tp tz
    apply sub_eq_zero.mp
    -- Compute P * Az_el - Az_el * P
    have hP_Az : WeylA2InvXParam.P * td.Az_el - td.Az_el * WeylA2InvXParam.P =
        td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 0 td.Az_mv) -
          algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvX_Q td.Az_mv)) := by
      unfold Az_el
      rw [mul_invD_mul, P_mul_Xinv_pow_mv 6 td.Az_mv, show ((6 : ℕ) : ℚ) = 6 by norm_num]
      simp only [mul_sub, mul_add, mul_assoc]
      abel
    -- Compute Z * Az_el - Az_el * Z
    have hZ_Az : WeylA2InvXParam.Z * td.Az_el - td.Az_el * WeylA2InvXParam.Z =
        td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv)) := by
      unfold Az_el
      rw [mul_invD_mul, Z_mul_Xinv_pow_mv 6 td.Az_mv, mul_add]
      simp only [mul_assoc]; abel
    -- Compute Z * Ap_el - Ap_el * Z
    have hZ_Ap : WeylA2InvXParam.Z * td.Ap_el - td.Ap_el * WeylA2InvXParam.Z =
        td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Ap_mv)) := by
      unfold Ap_el
      rw [mul_invD_mul, Z_mul_Xinv_pow_mv 8 td.Ap_mv, mul_add]
      simp only [mul_assoc]; abel
    -- Commutator of (2 * Xinv^2 * Z) with Z is 0
    have h2Z : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
        WeylA2InvXParam.Z =
        WeylA2InvXParam.Z * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
          (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) := by
      rw [mul_alg_mul, ← mul_assoc WeylA2InvXParam.Z, Z_comm_Xinv_pow 2]
      simp only [mul_assoc]
    -- Commutator of (2 * Xinv^2 * Z) with Az_el
    have h2Z_Az : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
        td.Az_el - td.Az_el * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
          (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
        td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv))) := by
      have hAz_X2 : td.Az_el * (WeylA2InvXParam.Xinv ^ 2) = WeylA2InvXParam.Xinv ^ 2 * td.Az_el := by
        rw [sq, ← mul_assoc, td.Az_el_comm_Xinv, mul_assoc, td.Az_el_comm_Xinv, ← mul_assoc]
      calc (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) * td.Az_el -
            td.Az_el * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z))
          = algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z * td.Az_el - td.Az_el * WeylA2InvXParam.Z) := by
              rw [mul_sub]
              have hr : td.Az_el * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
                  algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 * (td.Az_el * WeylA2InvXParam.Z) := by
                rw [mul_alg_mul, ← mul_assoc td.Az_el, hAz_X2]; simp only [mul_assoc]
              rw [hr]; simp only [mul_assoc]
        _ = algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 *
              (td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv))) := by
              rw [hZ_Az]
        _ = td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv))) := by
              rw [mul_invD_mul]
              apply congrArg (td.invD * ·)
              rw [mul_assoc, ← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add]
    -- Combine everything into `-td.invD * Xinv^8 * mvToWeylInvX_Q Wp = 0`!
    have hsplit : (-WeylA2InvXParam.P - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) + td.Ap_el) *
          (WeylA2InvXParam.Z + td.Az_el) -
        (WeylA2InvXParam.Z + td.Az_el) *
          (-WeylA2InvXParam.P - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) + td.Ap_el) =
        -(WeylA2InvXParam.P * td.Az_el - td.Az_el * WeylA2InvXParam.P) -
        ((algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) * td.Az_el -
          td.Az_el * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z))) -
        (WeylA2InvXParam.Z * td.Ap_el - td.Ap_el * WeylA2InvXParam.Z) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg]
      rw [WeylA2InvXParam.comm_P_Z, h2Z, td.Ap_el_comm_Az_el]
      abel
    rw [hsplit, hP_Az, h2Z_Az, hZ_Ap]
    have hmv0 : mvToWeylInvX_Q Wp = 0 := by rw [hWp, map_zero]
    have hexpand : td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q Wp) =
        td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 0 td.Az_mv) -
          algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvX_Q td.Az_mv)) +
        td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv))) +
        td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Ap_mv)) := by
      simp only [Wp, map_add, map_sub, map_mul, map_pow, mvToWeylInvX_Q_X0, mvToWeylInvX_Q_C,
                 Int.cast_ofNat]
      simp only [mul_add, mul_sub]
      have h82 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 8 * WeylA2InvXParam.X ^ 2 =
          WeylA2InvXParam.Xinv ^ 6 := Xinv_pow_mul_X_pow_cancel (by decide)
      have h81 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 8 * WeylA2InvXParam.X =
          WeylA2InvXParam.Xinv ^ 7 := by
        simpa using Xinv_pow_mul_X_pow_cancel (n := 8) (k := 1) (by decide)
      have h6c : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 8 *
          (algebraMap ℚ _ 6 * (WeylA2InvXParam.X * mvToWeylInvX_Q td.Az_mv)) =
          algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvX_Q td.Az_mv) := by
        rw [mul_alg_mul, ← mul_assoc (WeylA2InvXParam.Xinv ^ 8), h81]
      have h2c : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 8 *
          (algebraMap ℚ _ 2 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv)) =
          algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv)) :=
        mul_alg_mul 2 _ _
      rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 8), h82, h6c, h2c]
    have hzero : td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q Wp) = 0 := by
      rw [hmv0, mul_zero, mul_zero]
    rw [hexpand] at hzero
    set tA := td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 0 td.Az_mv) -
      algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvX_Q td.Az_mv))
    set tB := td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv)))
    set tC := td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Ap_mv))
    calc -tA - tB - tC = -(tA + tB + tC) := by abel
      _ = 0 := by rw [hzero, neg_zero]
  · -- tp * tq = tq * tp
    unfold tp tq
    apply sub_eq_zero.mp
    have hP_2Xi : WeylA2InvXParam.P * (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) -
        (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) * WeylA2InvXParam.P =
        -(algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2) := by
      rw [mul_alg_mul, P_mul_Xinv, mul_sub, sq]
      simp only [mul_assoc]; abel
    have h2Z_Q : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
        WeylA2InvXParam.Q -
        WeylA2InvXParam.Q * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
          (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
        algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2 := by
      have hr : WeylA2InvXParam.Q * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
          (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
          algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Q * WeylA2InvXParam.Z) := by
        rw [mul_alg_mul, ← mul_assoc WeylA2InvXParam.Q, Q_comm_Xinv_pow 2]; simp only [mul_assoc]
      rw [hr]
      calc algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) * WeylA2InvXParam.Q -
            algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Q * WeylA2InvXParam.Z)
          = algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 *
              (WeylA2InvXParam.Z * WeylA2InvXParam.Q - WeylA2InvXParam.Q * WeylA2InvXParam.Z) := by
              rw [mul_sub]; simp only [mul_assoc]
        _ = algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 := by rw [hZQ, mul_one]
    have h2Z_2Xi : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
        (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) =
        (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) *
          (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) := by
      have hpow : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 2 * WeylA2InvXParam.Xinv =
          WeylA2InvXParam.Xinv * WeylA2InvXParam.Xinv ^ 2 := by rw [sq, mul_assoc]
      rw [mul_alg_mul, mul_alg_mul]
      apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) 2 * ·)
      rw [mul_assoc (algebraMap ℚ (WeylA2InvX ℚ) 2), mul_assoc (algebraMap ℚ (WeylA2InvX ℚ) 2)]
      apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) 2 * ·)
      rw [mul_assoc, Z_comm_Xinv, ← mul_assoc, hpow, mul_assoc]
    have hAp_2Xi : td.Ap_el * (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) =
        (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) * td.Ap_el := by
      rw [mul_alg_mul, td.Ap_el_comm_Xinv, ← mul_assoc]
    set aP := (WeylA2InvXParam.P : WeylA2InvX ℚ)
    set aQ := (WeylA2InvXParam.Q : WeylA2InvX ℚ)
    set a2Xi := algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv
    set a2Z := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)
    set aAp := td.Ap_el
    have hPQ : aP * aQ = aQ * aP := WeylA2InvXParam.comm_P_Q
    have hApQ : aAp * aQ = aQ * aAp := td.Ap_el_comm_Q
    calc (-aP - a2Z + aAp) * (aQ + a2Xi) - (aQ + a2Xi) * (-aP - a2Z + aAp)
        = -(aP * a2Xi - a2Xi * aP) - (a2Z * aQ - aQ * a2Z) := by
            simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg]
            rw [hPQ, h2Z_2Xi, hApQ, hAp_2Xi]; abel
      _ = 0 := by rw [hP_2Xi, h2Z_Q]; abel
  · -- tz * tx = tx * tz
    unfold tz tx
    simp only [mul_neg, neg_mul, add_mul, mul_add]
    rw [WeylA2InvXParam.comm_Z_X, td.Az_el_comm_X]
    abel

/-- Induced `ℚ`-algebra endomorphism `tildeTau : A₂(ℚ)[x⁻¹] →ₐ[ℚ] A₂(ℚ)[x⁻¹]`. -/
def toAlgHom {td : TildeTauData}
    (hb : td.boundOk = true) (hw : td.checkWeyl KRON_BX KRON_BQ = true) :
    WeylA2InvX ℚ →ₐ[ℚ] WeylA2InvX ℚ :=
  WeylA2InvXParam.liftWeylA2InvXParam tx txinv tq td.tp td.tz
    (by simp [tx, txinv, WeylA2InvXParam.X_mul_Xinv])
    (by simp [tx, txinv, WeylA2InvXParam.Xinv_mul_X])
    (weylRelations_of_kron hb hw)

lemma toAlgHom_X {td : TildeTauData} (hb hw) : td.toAlgHom hb hw WeylA2InvXParam.X = tx :=
  WeylA2InvXParam.liftWeylA2InvXParam_X _ _ _ _ _ _ _ _

lemma toAlgHom_Xinv {td : TildeTauData} (hb hw) : td.toAlgHom hb hw WeylA2InvXParam.Xinv = txinv :=
  WeylA2InvXParam.liftWeylA2InvXParam_Xinv _ _ _ _ _ _ _ _

lemma toAlgHom_Q {td : TildeTauData} (hb hw) : td.toAlgHom hb hw WeylA2InvXParam.Q = tq :=
  WeylA2InvXParam.liftWeylA2InvXParam_Q _ _ _ _ _ _ _ _

lemma toAlgHom_P {td : TildeTauData} (hb hw) : td.toAlgHom hb hw WeylA2InvXParam.P = td.tp :=
  WeylA2InvXParam.liftWeylA2InvXParam_P _ _ _ _ _ _ _ _

lemma toAlgHom_Z {td : TildeTauData} (hb hw) : td.toAlgHom hb hw WeylA2InvXParam.Z = td.tz :=
  WeylA2InvXParam.liftWeylA2InvXParam_Z _ _ _ _ _ _ _ _

/-- Action of `toAlgHom` on `upolyToMv`: cleared by `X^N` to `tauShiftUpoly N u`. -/
lemma toAlgHom_upolyToMv {td : TildeTauData} (hb hw) :
    ∀ (N : ℕ) (u : UPoly), u.length ≤ N + 1 →
      WeylA2InvXParam.X ^ N * td.toAlgHom hb hw (mvToWeylInvX_Q (upolyToMv u)) =
      mvToWeylInvX_Q (tauShiftUpoly N u)
  | _, [], _ => by simp [upolyToMv, tauShiftUpoly]
  | 0, [a], _ => by
      simp [upolyToMv, tauShiftUpoly]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | n + 1, a :: as, hlen => by
      have hlen' : as.length ≤ n + 1 := by simp at hlen; omega
      simp only [upolyToMv, tauShiftUpoly, map_add, map_mul, map_pow, mvToWeylInvX_Q_C,
                 mvToWeylInvX_Q_X0, mvToWeylInvX_Q_X1, AlgHom.commutes, td.toAlgHom_Q hb hw]
      rw [mul_add]
      refine congrArg₂ (· + ·) (Algebra.commutes _ _).symm ?_
      have hX_tq : (WeylA2InvXParam.X : WeylA2InvX ℚ) ^ (n + 1) * tq =
          (WeylA2InvXParam.X * WeylA2InvXParam.Q + algebraMap ℚ _ 2) * WeylA2InvXParam.X ^ n := by
        unfold tq
        rw [pow_succ', mul_add, add_mul]
        have h1 : (WeylA2InvXParam.X : WeylA2InvX ℚ) * WeylA2InvXParam.X ^ n * WeylA2InvXParam.Q =
            WeylA2InvXParam.X * WeylA2InvXParam.Q * WeylA2InvXParam.X ^ n := by
          have hcomm : ∀ k : ℕ, (WeylA2InvXParam.X : WeylA2InvX ℚ) ^ k * WeylA2InvXParam.Q =
              WeylA2InvXParam.Q * WeylA2InvXParam.X ^ k := fun k => by
            induction k with
            | zero => simp
            | succ j ih => rw [pow_succ, mul_assoc, WeylA2InvXParam.comm_X_Q, ← mul_assoc, ih, mul_assoc]
          rw [mul_assoc, hcomm n, ← mul_assoc]
        have h2 : (WeylA2InvXParam.X : WeylA2InvX ℚ) * WeylA2InvXParam.X ^ n *
            (algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv) =
            algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.X ^ n := by
          rw [mul_alg_mul, mul_assoc]
          have hX_Xi : ∀ k : ℕ, (WeylA2InvXParam.X : WeylA2InvX ℚ) ^ k * WeylA2InvXParam.Xinv =
              WeylA2InvXParam.Xinv * WeylA2InvXParam.X ^ k := fun k => by
            induction k with
            | zero => simp
            | succ j ih => rw [pow_succ, mul_assoc, Xinv_comm_X.symm, ← mul_assoc, ih, mul_assoc]
          rw [hX_Xi n, ← mul_assoc WeylA2InvXParam.X, WeylA2InvXParam.X_mul_Xinv, one_mul]
        rw [h1, h2]
      rw [← mul_assoc, hX_tq, mul_assoc, toAlgHom_upolyToMv hb hw n as hlen']
      simp only [Int.cast_ofNat]

/-- Action of `toAlgHom` on `bpolyToMv`: cleared by `X^N` to `tauShiftBpoly N p`. -/
lemma toAlgHom_bpolyToMv {td : TildeTauData} (hb hw) (N : ℕ) :
    ∀ p : BPoly, bpolyMaxQDeg p ≤ N + 1 →
      WeylA2InvXParam.X ^ N * td.toAlgHom hb hw (mvToWeylInvX_Q (bpolyToMv p)) =
      mvToWeylInvX_Q (tauShiftBpoly N p)
  | [], _ => by simp [bpolyToMv, tauShiftBpoly]
  | row :: rows, hdeg => by
      simp only [bpolyMaxQDeg, max_le_iff] at hdeg
      simp only [bpolyToMv, tauShiftBpoly, map_add, map_mul, map_neg, mvToWeylInvX_Q_X0,
                 td.toAlgHom_X hb hw, tx]
      rw [mul_add, toAlgHom_upolyToMv hb hw N row hdeg.1]
      apply congrArg (mvToWeylInvX_Q (tauShiftUpoly N row) + ·)
      have hcomm : (WeylA2InvXParam.X : WeylA2InvX ℚ) ^ N * (-WeylA2InvXParam.X) =
          (-WeylA2InvXParam.X) * WeylA2InvXParam.X ^ N := by
        rw [mul_neg, neg_mul, ← pow_succ, ← pow_succ']
      rw [← mul_assoc, hcomm, mul_assoc, toAlgHom_bpolyToMv hb hw N rows hdeg.2]

lemma toAlgHom_bpolyToMv_inv {td : TildeTauData} (hb hw) (N : ℕ) (p : BPoly)
    (hdeg : bpolyMaxQDeg p ≤ N + 1) :
    td.toAlgHom hb hw (mvToWeylInvX_Q (bpolyToMv p)) =
    WeylA2InvXParam.Xinv ^ N * mvToWeylInvX_Q (tauShiftBpoly N p) := by
  rw [← toAlgHom_bpolyToMv hb hw N p hdeg, ← mul_assoc, Xinv_pow_mul_X_pow, one_mul]

/-- Involutivity theorem: `tildeTau ∘ tildeTau = id` on `A₂(ℚ)[x⁻¹]`. -/
theorem involutive_of_kron {td : TildeTauData}
    (hb : td.boundOk = true) (hw : td.checkWeyl KRON_BX KRON_BQ = true)
    (hi : td.checkInvol KRON_BX KRON_BQ = true) :
    (td.toAlgHom hb hw).comp (td.toAlgHom hb hw) = AlgHom.id ℚ (WeylA2InvX ℚ) := by
  have hb' := hb
  unfold boundOk at hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  rcases hb' with ⟨⟨⟨_, _⟩, hAp_b⟩, hAz_b⟩
  have hAp_deg : bpolyMaxQDeg td.Ap_bp ≤ 7 := by
    unfold bpolySlotBoundOk at hAp_b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAp_b; exact hAp_b.1.1.1.1.1.1
  have hAz_deg : bpolyMaxQDeg td.Az_bp ≤ 6 := by
    unfold bpolySlotBoundOk at hAz_b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAz_b; exact hAz_b.1.1.1.1.1.1
  have bAp := bpolySlotBoundOk_sound hAp_b
  have bAz := bpolySlotBoundOk_sound hAz_b
  have hAp_l1 : bpolyL1 td.Ap_bp ≤ pow2_180 := by
    unfold bpolySlotBoundOk at hAp_b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAp_b; exact hAp_b.1.1.1.1.1.2
  have hAz_l1 : bpolyL1 td.Az_bp ≤ pow2_180 := by
    unfold bpolySlotBoundOk at hAz_b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAz_b; exact hAz_b.1.1.1.1.1.2
  unfold checkInvol at hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  rcases hi with ⟨hi_z, hi_p⟩
  -- Deduce `x^5 Az + T_5(Az) = 0`
  set Iz : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 ^ 5 * td.Az_mv + tauShiftBpoly 5 td.Az_bp
  have hIz : Iz = 0 := by
    apply mvPoly2_eq_zero_of_kron Iz
    · exact degQ_add_le (degQ_X0_pow_mul_le 5 (degQ_mono (D₂ := KRON_DQ) bAz.1 (by decide)))
        (degQ_mono (D₂ := KRON_DQ) (degQ_tauShiftBpoly_le 5 td.Az_bp) (by decide))
    · have l1 := (l1Norm_X0_pow_mul_le 5 td.Az_mv).trans bAz.2.1
      have l2 := (l1Norm_tauShiftBpoly_le 5 td.Az_bp).trans (Nat.mul_le_mul_left (3 ^ 5) hAz_l1)
      have ha := l1Norm_add_le (MvPolynomial.X 0 ^ 5 * td.Az_mv) (tauShiftBpoly 5 td.Az_bp)
      have hbig : (1 + 3 ^ 5) * pow2_180 < KRON_M := pow2_180_mul_lt_KRON_M (by decide)
      dsimp only [Iz]; omega
    · simp only [Iz, Az_mv, map_add, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero]
      rw [← bpolyEval_eq_eval, ← bpolyEvalT_eq_eval 5 KRON_BX KRON_BQ td.Az_bp hAz_deg, ← intPowNat_eq_pow]
      exact hi_z
  -- Deduce `T_6(Ap) - x^6 Ap - 2 x^6 Az = 0`
  set Ip : MvPolynomial (Fin 2) ℤ :=
    tauShiftBpoly 6 td.Ap_bp - MvPolynomial.X 0 ^ 6 * td.Ap_mv -
    MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 6 * td.Az_mv)
  have hIp : Ip = 0 := by
    apply mvPoly2_eq_zero_of_kron Ip
    · exact degQ_sub_le (degQ_sub_le (degQ_mono (D₂ := KRON_DQ) (degQ_tauShiftBpoly_le 6 td.Ap_bp) (by decide))
        (degQ_X0_pow_mul_le 6 (degQ_mono (D₂ := KRON_DQ) bAp.1 (by decide))))
        (degQ_C_mul_le 2 (degQ_X0_pow_mul_le 6 (degQ_mono (D₂ := KRON_DQ) bAz.1 (by decide))))
    · have l1 := (l1Norm_tauShiftBpoly_le 6 td.Ap_bp).trans (Nat.mul_le_mul_left (3 ^ 6) hAp_l1)
      have l2 := (l1Norm_X0_pow_mul_le 6 td.Ap_mv).trans bAp.2.1
      have l3 : l1Norm (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 6 * td.Az_mv)) ≤ 2 * pow2_180 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 6 _).trans bAz.2.1)
      have hs1 := l1Norm_sub_le (tauShiftBpoly 6 td.Ap_bp) (MvPolynomial.X 0 ^ 6 * td.Ap_mv)
      have hs2 := l1Norm_sub_le (tauShiftBpoly 6 td.Ap_bp - MvPolynomial.X 0 ^ 6 * td.Ap_mv)
        (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 6 * td.Az_mv))
      have hbig : (3 ^ 6 + 3) * pow2_180 < KRON_M := pow2_180_mul_lt_KRON_M (by decide)
      dsimp only [Ip]; omega
    · simp only [Ip, Ap_mv, Az_mv, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
                 MvPolynomial.eval_C, Matrix.cons_val_zero]
      rw [← bpolyEval_eq_eval, ← bpolyEval_eq_eval,
          ← bpolyEvalT_eq_eval 6 KRON_BX KRON_BQ td.Ap_bp hAp_deg]
      have h6 : KRON_BX ^ 6 = KRON_BX * intPowNat KRON_BX 5 := by
        rw [intPowNat_eq_pow, ← pow_succ']
      rw [h6]; linarith
  -- Check agreement on all 4 generators X, Q, P, Z via `algHom_ext_gens`
  set τ := td.toAlgHom hb hw
  apply WeylA2InvXParam.algHom_ext_gens
  · -- X
    simp only [AlgHom.comp_apply, AlgHom.id_apply, τ, td.toAlgHom_X hb hw, tx, map_neg, neg_neg]
  · -- Q
    simp only [AlgHom.comp_apply, AlgHom.id_apply, τ, td.toAlgHom_Q hb hw, tq, map_add, map_mul,
               AlgHom.commutes, td.toAlgHom_Xinv hb hw, txinv, mul_neg]
    abel
  · -- P
    simp only [AlgHom.comp_apply, AlgHom.id_apply, τ, td.toAlgHom_P hb hw, tp, map_add, map_sub,
               map_neg, map_mul, map_pow, AlgHom.commutes, td.toAlgHom_Xinv hb hw,
               td.toAlgHom_Z hb hw, txinv, tz, even_two.neg_pow]
    have htau_Ap : τ td.Ap_el =
        td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvX_Q (tauShiftBpoly 6 td.Ap_bp)) := by
      unfold Ap_el Ap_mv
      simp only [map_mul, map_pow, τ, invD, AlgHom.commutes, td.toAlgHom_Xinv hb hw, txinv,
                 (by decide : Even 8).neg_pow]
      rw [td.toAlgHom_bpolyToMv_inv hb hw 6 td.Ap_bp hAp_deg]
      apply congrArg (td.invD * ·)
      rw [← mul_assoc, ← pow_add]
    rw [htau_Ap]
    have hmv0 : mvToWeylInvX_Q Ip = 0 := by rw [hIp, map_zero]
    have hAp_id : td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvX_Q (tauShiftBpoly 6 td.Ap_bp)) -
        td.Ap_el - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el) = 0 := by
      have hexp : td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvX_Q Ip) =
          td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvX_Q (tauShiftBpoly 6 td.Ap_bp)) -
          td.Ap_el - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el) := by
        simp only [Ip, map_sub, map_mul, map_pow, mvToWeylInvX_Q_X0, mvToWeylInvX_Q_C, Int.cast_ofNat,
                   mul_sub, Ap_el, Az_el]
        have h146 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 14 * WeylA2InvXParam.X ^ 6 =
            WeylA2InvXParam.Xinv ^ 8 := Xinv_pow_mul_X_pow_cancel (by decide)
        have h2c : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 14 *
            (algebraMap ℚ _ 2 * (WeylA2InvXParam.X ^ 6 * mvToWeylInvX_Q td.Az_mv)) =
            algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q td.Az_mv) := by
          rw [mul_alg_mul, ← mul_assoc (WeylA2InvXParam.Xinv ^ 14), h146]
        have hAz2 : algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 *
            (td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q td.Az_mv))) =
            td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q td.Az_mv)) := by
          rw [mul_invD_mul, mul_invD_mul]
          apply congrArg (td.invD * ·)
          apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) 2 * ·)
          rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add]
        rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 14), h146, h2c, hAz2]
      rw [← hexp, hmv0, mul_zero, mul_zero]
    calc -(-WeylA2InvXParam.P -
            algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) + td.Ap_el) -
          algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z + td.Az_el)) +
          td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvX_Q (tauShiftBpoly 6 td.Ap_bp))
        = WeylA2InvXParam.P +
          (td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvX_Q (tauShiftBpoly 6 td.Ap_bp)) -
            td.Ap_el - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el)) := by
            simp only [mul_add]
            set p0 := (WeylA2InvXParam.P : WeylA2InvX ℚ)
            set p1 := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)
            set p2 := td.Ap_el
            set p3 := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el)
            set p4 := td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvX_Q (tauShiftBpoly 6 td.Ap_bp))
            abel
      _ = WeylA2InvXParam.P := by rw [hAp_id, add_zero]
  · -- Z
    simp only [AlgHom.comp_apply, AlgHom.id_apply, τ, td.toAlgHom_Z hb hw, tz, map_add]
    have htau_Az : τ td.Az_el =
        td.invD * (WeylA2InvXParam.Xinv ^ 11 * mvToWeylInvX_Q (tauShiftBpoly 5 td.Az_bp)) := by
      unfold Az_el Az_mv
      simp only [map_mul, map_pow, τ, invD, AlgHom.commutes, td.toAlgHom_Xinv hb hw, txinv,
                 (by decide : Even 6).neg_pow]
      rw [td.toAlgHom_bpolyToMv_inv hb hw 5 td.Az_bp hAz_deg]
      apply congrArg (td.invD * ·)
      rw [← mul_assoc, ← pow_add]
    rw [htau_Az]
    have hmv0 : mvToWeylInvX_Q Iz = 0 := by rw [hIz, map_zero]
    have hAz_id : td.Az_el +
        td.invD * (WeylA2InvXParam.Xinv ^ 11 * mvToWeylInvX_Q (tauShiftBpoly 5 td.Az_bp)) = 0 := by
      have hexp : td.invD * (WeylA2InvXParam.Xinv ^ 11 * mvToWeylInvX_Q Iz) =
          td.Az_el +
          td.invD * (WeylA2InvXParam.Xinv ^ 11 * mvToWeylInvX_Q (tauShiftBpoly 5 td.Az_bp)) := by
        simp only [Iz, map_add, map_mul, map_pow, mvToWeylInvX_Q_X0, mul_add, Az_el]
        have h115 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 11 * WeylA2InvXParam.X ^ 5 =
            WeylA2InvXParam.Xinv ^ 6 := Xinv_pow_mul_X_pow_cancel (by decide)
        rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 11), h115]
      rw [← hexp, hmv0, mul_zero, mul_zero]
    rw [add_assoc, hAz_id, add_zero]

-- Cleared constant-slot polynomials for `tp^2`, `tp*tz`, `tz^2` (cleared by `D_tau^2 * x^16`)
def c_tp2_1 (td : TildeTauData) : MvPolynomial (Fin 2) ℤ :=
  -MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv -
    MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv)) -
  MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.Ap_mv) +
  td.Ap_mv * td.Ap_mv

def c_tptz_1 (td : TildeTauData) : MvPolynomial (Fin 2) ℤ :=
  -MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv -
    MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv)) -
  MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.Az_mv) +
  MvPolynomial.X 0 ^ 2 * (td.Ap_mv * td.Az_mv)

def c_tz2_1 (td : TildeTauData) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 1 td.Az_mv) +
  MvPolynomial.X 0 ^ 4 * (td.Az_mv * td.Az_mv)

private lemma invD_mul_D (td : TildeTauData) (hD : (td.D_tau : ℚ) ≠ 0) :
    td.invD * algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) = 1 := by
  unfold invD
  rw [← map_mul, one_div_mul_cancel hD, map_one]

private lemma invD_sq_mul_D (td : TildeTauData) (hD : (td.D_tau : ℚ) ≠ 0) :
    (td.invD * td.invD) * algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) = td.invD := by
  rw [mul_assoc, invD_mul_D td hD, mul_one]

private lemma Xinv_pow_mul_alg_X_pow (n k : ℕ) (hk : k ≤ n) (c : ℚ) (u : WeylA2InvX ℚ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n *
      (algebraMap ℚ (WeylA2InvX ℚ) c * (WeylA2InvXParam.X ^ k * u)) =
    algebraMap ℚ (WeylA2InvX ℚ) c * (WeylA2InvXParam.Xinv ^ (n - k) * u) := by
  rw [mul_alg_mul, ← mul_assoc (WeylA2InvXParam.Xinv ^ n), Xinv_pow_mul_X_pow_cancel hk]

private lemma Xinv_pow_mul_alg2_X_pow (n k : ℕ) (hk : k ≤ n) (c₁ c₂ : ℚ) (u : WeylA2InvX ℚ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n *
      ((algebraMap ℚ (WeylA2InvX ℚ) c₁ * algebraMap ℚ (WeylA2InvX ℚ) c₂) * (WeylA2InvXParam.X ^ k * u)) =
    (algebraMap ℚ (WeylA2InvX ℚ) c₁ * algebraMap ℚ (WeylA2InvX ℚ) c₂) *
      (WeylA2InvXParam.Xinv ^ (n - k) * u) := by
  rw [← map_mul, Xinv_pow_mul_alg_X_pow n k hk, map_mul]

private lemma invD_sq_Xinv16_mul_mv (td : TildeTauData) (k : ℕ) (hk : k ≤ 16)
    (c : ℚ) (f : MvPolynomial (Fin 2) ℤ) :
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 *
      (algebraMap ℚ (WeylA2InvX ℚ) c * (WeylA2InvXParam.X ^ k * mvToWeylInvX_Q f))) =
    (td.invD * td.invD * algebraMap ℚ (WeylA2InvX ℚ) c) *
      (WeylA2InvXParam.Xinv ^ (16 - k) * mvToWeylInvX_Q f) := by
  rw [Xinv_pow_mul_alg_X_pow 16 k hk, ← mul_assoc]

private lemma Az_el_sq (td : TildeTauData) :
    td.Az_el * td.Az_el =
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 12 * mvToWeylInvX_Q (td.Az_mv * td.Az_mv)) := by
  unfold Az_el
  rw [invD_mul_invD_pull, map_mul]
  apply congrArg ((td.invD * td.invD) * ·)
  calc WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q td.Az_mv * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q td.Az_mv)
      = (WeylA2InvXParam.Xinv ^ 6 * WeylA2InvXParam.Xinv ^ 6) * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q td.Az_mv) := by
          simp only [mul_assoc]; rw [← mul_assoc (mvToWeylInvX_Q td.Az_mv), ← Xinv_pow_comm_mvToWeylInvX]
          simp only [mul_assoc]
    _ = _ := by rw [← pow_add]

private lemma Ap_el_mul_Az_el (td : TildeTauData) :
    td.Ap_el * td.Az_el =
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvX_Q (td.Ap_mv * td.Az_mv)) := by
  unfold Ap_el Az_el
  rw [invD_mul_invD_pull, map_mul]
  apply congrArg ((td.invD * td.invD) * ·)
  calc WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q td.Ap_mv * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q td.Az_mv)
      = (WeylA2InvXParam.Xinv ^ 8 * WeylA2InvXParam.Xinv ^ 6) * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q td.Az_mv) := by
          simp only [mul_assoc]; rw [← mul_assoc (mvToWeylInvX_Q td.Ap_mv), ← Xinv_pow_comm_mvToWeylInvX]
          simp only [mul_assoc]
    _ = _ := by rw [← pow_add]

private lemma Ap_el_sq (td : TildeTauData) :
    td.Ap_el * td.Ap_el =
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q (td.Ap_mv * td.Ap_mv)) := by
  unfold Ap_el
  rw [invD_mul_invD_pull, map_mul]
  apply congrArg ((td.invD * td.invD) * ·)
  calc WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q td.Ap_mv * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q td.Ap_mv)
      = (WeylA2InvXParam.Xinv ^ 8 * WeylA2InvXParam.Xinv ^ 8) * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q td.Ap_mv) := by
          simp only [mul_assoc]; rw [← mul_assoc (mvToWeylInvX_Q td.Ap_mv), ← Xinv_pow_comm_mvToWeylInvX]
          simp only [mul_assoc]
    _ = _ := by rw [← pow_add]

private lemma tz_sq_normal (td : TildeTauData) (hD : (td.D_tau : ℚ) ≠ 0) :
    td.tz * td.tz =
    WeylA2InvXParam.Z * WeylA2InvXParam.Z +
    (algebraMap ℚ _ 2 * td.Az_el) * WeylA2InvXParam.Z +
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tz2_1) := by
  have hZ_Az : WeylA2InvXParam.Z * td.Az_el =
      td.Az_el * WeylA2InvXParam.Z +
        td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv)) := by
    unfold Az_el
    rw [mul_invD_mul, Z_mul_Xinv_pow_mv 6 td.Az_mv, mul_add]
    simp only [mul_assoc]
  have hc : (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tz2_1) =
      td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv)) + td.Az_el * td.Az_el := by
    rw [td.Az_el_sq]
    simp only [c_tz2_1, map_add, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [invD_sq_Xinv16_mul_mv td 10 (by decide), invD_sq_mul_D td hD]
    · apply congrArg ((td.invD * td.invD) * ·)
      rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 16), Xinv_pow_mul_X_pow_cancel (by decide)]
  unfold tz
  rw [hc]
  simp only [add_mul, mul_add, hZ_Az]
  have h2 : (algebraMap ℚ (WeylA2InvX ℚ) 2 * td.Az_el) * WeylA2InvXParam.Z =
      td.Az_el * WeylA2InvXParam.Z + td.Az_el * WeylA2InvXParam.Z := by
    have : (2 : ℚ) = 1 + 1 := by norm_num
    rw [this, map_add, map_one, add_mul, one_mul, add_mul]
  rw [h2]
  set z2 := (WeylA2InvXParam.Z : WeylA2InvX ℚ) * WeylA2InvXParam.Z
  set azZ := td.Az_el * WeylA2InvXParam.Z
  set dAz := td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv))
  set az2 := td.Az_el * td.Az_el
  abel

private lemma tp_mul_tz_normal (td : TildeTauData) (hD : (td.D_tau : ℚ) ≠ 0) :
    td.tp * td.tz =
    -(WeylA2InvXParam.P * WeylA2InvXParam.Z) +
    (-(algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2)) * (WeylA2InvXParam.Z * WeylA2InvXParam.Z) +
    (-td.Az_el) * WeylA2InvXParam.P +
    (td.Ap_el - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el)) * WeylA2InvXParam.Z +
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tptz_1) := by
  have hP_Az : WeylA2InvXParam.P * td.Az_el =
      td.Az_el * WeylA2InvXParam.P +
        (td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 0 td.Az_mv)) -
          td.invD * (algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvX_Q td.Az_mv))) := by
    unfold Az_el
    rw [mul_invD_mul, P_mul_Xinv_pow_mv 6 td.Az_mv]
    simp only [mul_sub, mul_add, mul_assoc]
    have hc6 : ((6 : ℕ) : ℚ) = 6 := by norm_num
    rw [hc6]
    set t1 := td.invD * (WeylA2InvXParam.Xinv ^ 6 * (mvToWeylInvX_Q td.Az_mv * WeylA2InvXParam.P))
    set t2 := td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 0 td.Az_mv))
    set t3 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvX_Q td.Az_mv))
    abel
  have hZ_Az : WeylA2InvXParam.Z * td.Az_el =
      td.Az_el * WeylA2InvXParam.Z +
        td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv)) := by
    unfold Az_el
    rw [mul_invD_mul, Z_mul_Xinv_pow_mv 6 td.Az_mv, mul_add]
    simp only [mul_assoc]
  have h2Z_Az : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) * td.Az_el =
      (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el)) * WeylA2InvXParam.Z +
      td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv))) := by
    calc algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) * td.Az_el
        = algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z * td.Az_el)) := by
            simp only [mul_assoc]
      _ = algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el) * WeylA2InvXParam.Z +
          algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 *
            (td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv)))) := by
            rw [hZ_Az, mul_add, mul_add]; simp only [mul_assoc]
      _ = _ := by
            refine congrArg₂ (· + ·) rfl ?_
            rw [mul_invD_mul, mul_invD_mul]
            apply congrArg (td.invD * ·)
            apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) 2 * ·)
            rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add]
  have hc : (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tptz_1) =
      -(td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 0 td.Az_mv)) -
        td.invD * (algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvX_Q td.Az_mv))) -
      td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv))) +
      td.Ap_el * td.Az_el := by
    rw [td.Ap_el_mul_Az_el]
    simp only [c_tptz_1, map_add, map_sub, map_mul, map_neg, map_pow, mvToWeylInvX_Q_C,
               mvToWeylInvX_Q_X0, Int.cast_ofNat, mul_add, mul_sub, mul_neg, neg_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg₂ (· - ·) ?_ ?_
      · have hneg_sub : ∀ x y : WeylA2InvX ℚ, -x - -y = -(x - y) := fun x y => by abel
        rw [hneg_sub]
        apply congrArg Neg.neg
        refine congrArg₂ (· - ·) ?_ ?_
        · rw [invD_sq_Xinv16_mul_mv td 10 (by decide), invD_sq_mul_D td hD]
        · have h16_9 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 16 *
              (algebraMap ℚ _ (td.D_tau : ℚ) * (algebraMap ℚ _ 6 *
                (WeylA2InvXParam.X ^ 9 * mvToWeylInvX_Q td.Az_mv))) =
              algebraMap ℚ _ (td.D_tau : ℚ) * (algebraMap ℚ _ 6 *
                (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvX_Q td.Az_mv)) := by
            rw [mul_alg_mul, mul_alg_mul, ← mul_assoc (WeylA2InvXParam.Xinv ^ 16),
                Xinv_pow_mul_X_pow_cancel (by decide)]
          rw [h16_9, ← mul_assoc (td.invD * td.invD), invD_sq_mul_D td hD]
      · rw [← map_mul, invD_sq_Xinv16_mul_mv td 8 (by decide), mul_comm (2 : ℚ), map_mul,
            ← mul_assoc (td.invD * td.invD), invD_sq_mul_D td hD, mul_assoc]
    · apply congrArg ((td.invD * td.invD) * ·)
      rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 16), Xinv_pow_mul_X_pow_cancel (by decide)]
  unfold tp tz
  rw [hc]
  simp only [add_mul, mul_add, sub_mul, neg_mul]
  rw [hP_Az, h2Z_Az]
  simp only [mul_assoc]
  set tPZ := (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.Z
  set t2ZZ := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z * WeylA2InvXParam.Z))
  set tAzP := td.Az_el * WeylA2InvXParam.P
  set tApZ := td.Ap_el * WeylA2InvXParam.Z
  set t2AzZ := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * (td.Az_el * WeylA2InvXParam.Z))
  set tD0a := td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvX_Q (mvDeriv 0 td.Az_mv))
  set tD0b := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvX_Q td.Az_mv))
  set tD1 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Az_mv)))
  set tApAz := td.Ap_el * td.Az_el
  abel

private lemma tp_sq_normal (td : TildeTauData) (hD : (td.D_tau : ℚ) ≠ 0) :
    td.tp * td.tp =
    WeylA2InvXParam.P * WeylA2InvXParam.P +
    (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P * WeylA2InvXParam.Z) +
    (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 4) * (WeylA2InvXParam.Z * WeylA2InvXParam.Z) +
    (-(algebraMap ℚ _ 2 * td.Ap_el)) * WeylA2InvXParam.P +
    (-(algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 3) -
      algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) * WeylA2InvXParam.Z +
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tp2_1) := by
  have hP_Ap : WeylA2InvXParam.P * td.Ap_el =
      td.Ap_el * WeylA2InvXParam.P +
        (td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 0 td.Ap_mv)) -
          td.invD * (algebraMap ℚ _ 8 * (WeylA2InvXParam.Xinv ^ 9 * mvToWeylInvX_Q td.Ap_mv))) := by
    unfold Ap_el
    rw [mul_invD_mul, P_mul_Xinv_pow_mv 8 td.Ap_mv]
    simp only [mul_sub, mul_add, mul_assoc]
    have hc8 : ((8 : ℕ) : ℚ) = 8 := by norm_num
    rw [hc8]
    set t1 := td.invD * (WeylA2InvXParam.Xinv ^ 8 * (mvToWeylInvX_Q td.Ap_mv * WeylA2InvXParam.P))
    set t2 := td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 0 td.Ap_mv))
    set t3 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 8 * (WeylA2InvXParam.Xinv ^ 9 * mvToWeylInvX_Q td.Ap_mv))
    abel
  have hZ_Ap : WeylA2InvXParam.Z * td.Ap_el =
      td.Ap_el * WeylA2InvXParam.Z +
        td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Ap_mv)) := by
    unfold Ap_el
    rw [mul_invD_mul, Z_mul_Xinv_pow_mv 8 td.Ap_mv, mul_add]
    simp only [mul_assoc]
  have h2Z_Ap : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) * td.Ap_el =
      (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) * WeylA2InvXParam.Z +
      td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 10 * mvToWeylInvX_Q (mvDeriv 1 td.Ap_mv))) := by
    calc algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) * td.Ap_el
        = algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z * td.Ap_el)) := by
            simp only [mul_assoc]
      _ = algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el) * WeylA2InvXParam.Z +
          algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 *
            (td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 1 td.Ap_mv)))) := by
            rw [hZ_Ap, mul_add, mul_add]; simp only [mul_assoc]
      _ = _ := by
            refine congrArg₂ (· + ·) rfl ?_
            rw [mul_invD_mul, mul_invD_mul]
            apply congrArg (td.invD * ·)
            apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) 2 * ·)
            rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add]
  have hP_2Z : WeylA2InvXParam.P * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
      (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
      (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P * WeylA2InvXParam.Z) -
      (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 3) * WeylA2InvXParam.Z := by
    rw [mul_alg_mul, ← mul_assoc WeylA2InvXParam.P, P_mul_Xinv_pow 2, sub_mul, mul_sub]
    have hc2 : ((2 : ℕ) : ℚ) = 2 := by norm_num
    rw [hc2]
    have h4 : algebraMap ℚ (WeylA2InvX ℚ) 2 *
        (algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 3 * WeylA2InvXParam.Z) =
        algebraMap ℚ (WeylA2InvX ℚ) 4 * WeylA2InvXParam.Xinv ^ 3 * WeylA2InvXParam.Z := by
      simp only [← mul_assoc, ← map_mul]
      rw [show (2 : ℚ) * 2 = 4 by norm_num]
    rw [h4]; simp only [mul_assoc]
  have h2Z_P : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
      WeylA2InvXParam.P =
      (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P * WeylA2InvXParam.Z) := by
    simp only [mul_assoc]; rw [← WeylA2InvXParam.comm_P_Z]
  have h2Z_2Z : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
      (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 4) * (WeylA2InvXParam.Z * WeylA2InvXParam.Z) := by
    have hZ_X2 : WeylA2InvXParam.Z * WeylA2InvXParam.Xinv ^ 2 = WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z :=
      Z_comm_Xinv_pow 2
    calc algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) *
            (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z))
        = (algebraMap ℚ _ 2 * algebraMap ℚ _ 2) *
            (WeylA2InvXParam.Xinv ^ 2 * ((WeylA2InvXParam.Z * WeylA2InvXParam.Xinv ^ 2) * WeylA2InvXParam.Z)) := by
            rw [mul_alg_mul]; simp only [mul_assoc]
      _ = (algebraMap ℚ _ 2 * algebraMap ℚ _ 2) *
            ((WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.Z * WeylA2InvXParam.Z)) := by
            rw [hZ_X2]; simp only [mul_assoc]
      _ = _ := by rw [← map_mul, show (2 : ℚ) * 2 = 4 by norm_num, ← pow_add, ← mul_assoc]
  have hAp_2Z : td.Ap_el * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
      (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
      (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) * WeylA2InvXParam.Z := by
    have hX2 : td.Ap_el * WeylA2InvXParam.Xinv ^ 2 = WeylA2InvXParam.Xinv ^ 2 * td.Ap_el :=
      Commute.pow_right td.Ap_el_comm_Xinv 2
    rw [mul_alg_mul, ← mul_assoc td.Ap_el, hX2]
    simp only [mul_assoc]
  have hc : (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tp2_1) =
      -(td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 0 td.Ap_mv)) -
        td.invD * (algebraMap ℚ _ 8 * (WeylA2InvXParam.Xinv ^ 9 * mvToWeylInvX_Q td.Ap_mv))) -
      td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 10 * mvToWeylInvX_Q (mvDeriv 1 td.Ap_mv))) +
      td.Ap_el * td.Ap_el := by
    rw [td.Ap_el_sq]
    simp only [c_tp2_1, map_add, map_sub, map_mul, map_neg, map_pow, mvToWeylInvX_Q_C,
               mvToWeylInvX_Q_X0, Int.cast_ofNat, mul_add, mul_sub, mul_neg, neg_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg₂ (· - ·) ?_ ?_
      · have hneg_sub : ∀ x y : WeylA2InvX ℚ, -x - -y = -(x - y) := fun x y => by abel
        rw [hneg_sub]
        apply congrArg Neg.neg
        refine congrArg₂ (· - ·) ?_ ?_
        · rw [invD_sq_Xinv16_mul_mv td 8 (by decide), invD_sq_mul_D td hD]
        · have h16_7 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 16 *
              (algebraMap ℚ _ (td.D_tau : ℚ) * (algebraMap ℚ _ 8 *
                (WeylA2InvXParam.X ^ 7 * mvToWeylInvX_Q td.Ap_mv))) =
              algebraMap ℚ _ (td.D_tau : ℚ) * (algebraMap ℚ _ 8 *
                (WeylA2InvXParam.Xinv ^ 9 * mvToWeylInvX_Q td.Ap_mv)) := by
            rw [mul_alg_mul, mul_alg_mul, ← mul_assoc (WeylA2InvXParam.Xinv ^ 16),
                Xinv_pow_mul_X_pow_cancel (by decide)]
          rw [h16_7, ← mul_assoc (td.invD * td.invD), invD_sq_mul_D td hD]
      · rw [← map_mul, invD_sq_Xinv16_mul_mv td 6 (by decide), mul_comm (2 : ℚ), map_mul,
            ← mul_assoc (td.invD * td.invD), invD_sq_mul_D td hD, mul_assoc]
    · rfl
  unfold tp
  rw [hc]
  simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg]
  rw [hP_2Z, h2Z_P, h2Z_2Z, hP_Ap, h2Z_Ap, hAp_2Z]
  have h2plus2 : ∀ a : WeylA2InvX ℚ,
      algebraMap ℚ (WeylA2InvX ℚ) 2 * a + algebraMap ℚ (WeylA2InvX ℚ) 2 * a =
      algebraMap ℚ (WeylA2InvX ℚ) 4 * a := fun a => by
    rw [← add_mul, ← map_add, show (2 : ℚ) + 2 = 4 by norm_num]
  have h1plus1 : ∀ a : WeylA2InvX ℚ, a + a = algebraMap ℚ (WeylA2InvX ℚ) 2 * a := fun a => by
    have : (2 : ℚ) = 1 + 1 := by norm_num
    rw [this, map_add, map_one, add_mul, one_mul]
  have h4PZ : (algebraMap ℚ (WeylA2InvX ℚ) 4 * WeylA2InvXParam.Xinv ^ 2) *
        (WeylA2InvXParam.P * WeylA2InvXParam.Z) =
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P * WeylA2InvXParam.Z) +
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P * WeylA2InvXParam.Z) := by
    rw [← add_mul, h2plus2]
  have h2Ap : (algebraMap ℚ (WeylA2InvX ℚ) 2 * td.Ap_el) * WeylA2InvXParam.P =
      td.Ap_el * WeylA2InvXParam.P + td.Ap_el * WeylA2InvXParam.P := by
    rw [← h1plus1, add_mul]
  have h4Ap : (algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) * WeylA2InvXParam.Z =
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) * WeylA2InvXParam.Z +
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) * WeylA2InvXParam.Z := by
    rw [← add_mul, h2plus2]
  rw [h4PZ, h2Ap, h4Ap]
  set tPP := (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.P
  set t2PZ := (algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P * WeylA2InvXParam.Z)
  set t4Z := (algebraMap ℚ (WeylA2InvX ℚ) 4 * WeylA2InvXParam.Xinv ^ 3) * WeylA2InvXParam.Z
  set t4ZZ := (algebraMap ℚ (WeylA2InvX ℚ) 4 * WeylA2InvXParam.Xinv ^ 4) * (WeylA2InvXParam.Z * WeylA2InvXParam.Z)
  set tApP := td.Ap_el * WeylA2InvXParam.P
  set t2ApZ := (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) * WeylA2InvXParam.Z
  set tD0a := td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvX_Q (mvDeriv 0 td.Ap_mv))
  set tD0b := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 8 * (WeylA2InvXParam.Xinv ^ 9 * mvToWeylInvX_Q td.Ap_mv))
  set tD1 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 10 * mvToWeylInvX_Q (mvDeriv 1 td.Ap_mv)))
  set tAp2 := td.Ap_el * td.Ap_el
  abel

private lemma tau_norm_bound_lt_KRON_M :
    100 * (pow2_180 * pow2_180) * (3 ^ 22 * (3 * pow2_477)) < KRON_M := by
  rw [pow2_180_eq, pow2_477_eq, KRON_M_eq]
  have h3_22 : 3 ^ 22 < 2 ^ 35 := by decide
  have h300 : 300 < 2 ^ 9 := by decide
  have hsplit : (2 : ℕ) ^ 1000 = 2 ^ 119 * (2 ^ 9 * 2 ^ 35 * (2 ^ 180 * 2 ^ 180 * 2 ^ 477)) := by
    simp only [← pow_add]
  have hring : ∀ a c : ℕ, 100 * (a * a) * (3 ^ 22 * (3 * c)) = (300 * 3 ^ 22) * (a * a * c) :=
    fun a c => by ring
  rw [hsplit]
  have hpos1 : 0 < 2 ^ 180 * 2 ^ 180 * 2 ^ 477 := by positivity
  calc 100 * (2 ^ 180 * 2 ^ 180) * (3 ^ 22 * (3 * 2 ^ 477))
      = (300 * 3 ^ 22) * (2 ^ 180 * 2 ^ 180 * 2 ^ 477) := hring (2 ^ 180) (2 ^ 477)
    _ < (2 ^ 9 * 2 ^ 35) * (2 ^ 180 * 2 ^ 180 * 2 ^ 477) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' h300 h3_22) hpos1
    _ ≤ 2 ^ 119 * (2 ^ 9 * 2 ^ 35 * (2 ^ 180 * 2 ^ 180 * 2 ^ 477)) :=
        Nat.le_mul_of_pos_left _ (by positivity)

private lemma fixes_slots_zero_of_kron {td : TildeTauData} {op : FormalQuadOp}
    (hb : td.boundOk = true) (hop : op.boundOk = true)
    (hfix : td.checkFixesOp KRON_BX KRON_BQ op = true) :
    let a20 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c20
    let a11 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c11
    let a02 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c02
    let a10 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c10_0 + bpolyToMv op.c10_1
    let a01 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c01_0 + bpolyToMv op.c01_1
    let a00 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c00_0 + bpolyToMv op.c00_1 + bpolyToMv op.c00_2
    let ta20 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c20
    let ta11 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c11
    let ta02 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c02
    let ta10 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c10_0 + tauShiftBpoly 22 op.c10_1
    let ta01 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c01_0 + tauShiftBpoly 22 op.c01_1
    let ta00 : MvPolynomial (Fin 2) ℤ :=
      tauShiftBpoly 22 op.c00_0 + tauShiftBpoly 22 op.c00_1 + tauShiftBpoly 22 op.c00_2
    (ta20 - MvPolynomial.X 0 ^ 22 * a20 = 0) ∧
    (MvPolynomial.C 4 * ta20 - MvPolynomial.X 0 ^ 2 * ta11 - MvPolynomial.X 0 ^ 24 * a11 = 0) ∧
    (MvPolynomial.C 4 * ta20 - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11) +
      MvPolynomial.X 0 ^ 4 * ta02 - MvPolynomial.X 0 ^ 26 * a02 = 0) ∧
    (-MvPolynomial.C 2 * (td.Ap_mv * ta20) - MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11) -
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10) -
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 30 * a10) = 0) ∧
    ((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20 +
      (MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11 +
      MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
      MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10) +
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01) -
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01) = 0) ∧
    (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)) +
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)) +
      MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00) -
      MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 38 * a00) = 0) := by
  -- Extract bounds from hb and hop
  have hb' := hb
  unfold boundOk at hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  rcases hb' with ⟨⟨⟨_, hD_le⟩, hAp_b⟩, hAz_b⟩
  have bAp := bpolySlotBoundOk_sound hAp_b
  have bAz := bpolySlotBoundOk_sound hAz_b
  have hop' := hop
  unfold FormalQuadOp.boundOk at hop'
  simp only [Bool.and_eq_true] at hop'
  rcases hop' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h20, h11⟩, h02⟩, h10_0⟩, h01_0⟩, h00_0⟩, h10_1⟩, h01_1⟩, h00_1⟩, h00_2⟩
  have extract_deg_l1 : ∀ {p : BPoly}, bpolySlotBoundOk p 23 pow2_477 = true →
      bpolyMaxQDeg p ≤ 23 ∧ bpolyL1 p ≤ pow2_477 := fun h => by
    unfold bpolySlotBoundOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩
  have d20 := extract_deg_l1 h20; have d11 := extract_deg_l1 h11; have d02 := extract_deg_l1 h02
  have d10_0 := extract_deg_l1 h10_0; have d01_0 := extract_deg_l1 h01_0; have d00_0 := extract_deg_l1 h00_0
  have d10_1 := extract_deg_l1 h10_1; have d01_1 := extract_deg_l1 h01_1; have d00_1 := extract_deg_l1 h00_1
  have d00_2 := extract_deg_l1 h00_2
  -- Define the 6 `h=1` slot polynomials and their `T_22` shifts
  dsimp only
  set a20 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c20
  set a11 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c11
  set a02 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c02
  set a10 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c10_0 + bpolyToMv op.c10_1
  set a01 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c01_0 + bpolyToMv op.c01_1
  set a00 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c00_0 + bpolyToMv op.c00_1 + bpolyToMv op.c00_2
  set ta20 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c20
  set ta11 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c11
  set ta02 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c02
  set ta10 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c10_0 + tauShiftBpoly 22 op.c10_1
  set ta01 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c01_0 + tauShiftBpoly 22 op.c01_1
  set ta00 : MvPolynomial (Fin 2) ℤ :=
    tauShiftBpoly 22 op.c00_0 + tauShiftBpoly 22 op.c00_1 + tauShiftBpoly 22 op.c00_2
  -- Uniform `degQ ≤ 22` and `l1 ≤ 3^22 * (3 * pow2_477)` bounds on `a_ij` and `ta_ij`
  set L : ℕ := 3 ^ 22 * (3 * pow2_477)
  have hdeg_bpoly : ∀ {p : BPoly}, bpolyMaxQDeg p ≤ 23 → ∀ m ∈ (bpolyToMv p).support, m 1 ≤ 22 :=
    fun {p} hd => degQ_mono (D₂ := 22) (degQ_bpolyToMv_le_sub_one p) (by omega)
  have hda20 : ∀ m ∈ a20.support, m 1 ≤ 22 := hdeg_bpoly d20.1
  have hda11 : ∀ m ∈ a11.support, m 1 ≤ 22 := hdeg_bpoly d11.1
  have hda02 : ∀ m ∈ a02.support, m 1 ≤ 22 := hdeg_bpoly d02.1
  have hda10 : ∀ m ∈ a10.support, m 1 ≤ 22 := degQ_add_le (hdeg_bpoly d10_0.1) (hdeg_bpoly d10_1.1)
  have hda01 : ∀ m ∈ a01.support, m 1 ≤ 22 := degQ_add_le (hdeg_bpoly d01_0.1) (hdeg_bpoly d01_1.1)
  have hda00 : ∀ m ∈ a00.support, m 1 ≤ 22 :=
    degQ_add_le (degQ_add_le (hdeg_bpoly d00_0.1) (hdeg_bpoly d00_1.1)) (hdeg_bpoly d00_2.1)
  have hdta20 : ∀ m ∈ ta20.support, m 1 ≤ 22 := degQ_tauShiftBpoly_le 22 op.c20
  have hdta11 : ∀ m ∈ ta11.support, m 1 ≤ 22 := degQ_tauShiftBpoly_le 22 op.c11
  have hdta02 : ∀ m ∈ ta02.support, m 1 ≤ 22 := degQ_tauShiftBpoly_le 22 op.c02
  have hdta10 : ∀ m ∈ ta10.support, m 1 ≤ 22 :=
    degQ_add_le (degQ_tauShiftBpoly_le 22 _) (degQ_tauShiftBpoly_le 22 _)
  have hdta01 : ∀ m ∈ ta01.support, m 1 ≤ 22 :=
    degQ_add_le (degQ_tauShiftBpoly_le 22 _) (degQ_tauShiftBpoly_le 22 _)
  have hdta00 : ∀ m ∈ ta00.support, m 1 ≤ 22 :=
    degQ_add_le (degQ_add_le (degQ_tauShiftBpoly_le 22 _) (degQ_tauShiftBpoly_le 22 _))
      (degQ_tauShiftBpoly_le 22 _)
  have hla_bpoly : ∀ {p : BPoly}, bpolyL1 p ≤ pow2_477 → l1Norm (bpolyToMv p) ≤ pow2_477 :=
    fun {p} hl => (l1Norm_bpolyToMv_le p).trans hl
  have hlta_bpoly : ∀ {p : BPoly}, bpolyL1 p ≤ pow2_477 → l1Norm (tauShiftBpoly 22 p) ≤ 3 ^ 22 * pow2_477 :=
    fun {p} hl => (l1Norm_tauShiftBpoly_le 22 p).trans (Nat.mul_le_mul_left _ hl)
  have hL_eq : L = 3 * (3 ^ 22 * pow2_477) := by dsimp only [L]; ring
  have hP_le_tP : pow2_477 ≤ 3 ^ 22 * pow2_477 := Nat.le_mul_of_pos_left _ (by decide : 0 < 3 ^ 22)
  have hla20 : l1Norm a20 ≤ L := by have := hla_bpoly d20.2; dsimp only [a20]; omega
  have hla11 : l1Norm a11 ≤ L := by have := hla_bpoly d11.2; dsimp only [a11]; omega
  have hla02 : l1Norm a02 ≤ L := by have := hla_bpoly d02.2; dsimp only [a02]; omega
  have hla10 : l1Norm a10 ≤ L := by
    have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hla_bpoly d10_0.2) (hla_bpoly d10_1.2))
    dsimp only [a10]; omega
  have hla01 : l1Norm a01 ≤ L := by
    have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hla_bpoly d01_0.2) (hla_bpoly d01_1.2))
    dsimp only [a01]; omega
  have hla00 : l1Norm a00 ≤ L := by
    have h1 := (l1Norm_add_le _ _).trans (Nat.add_le_add (hla_bpoly d00_0.2) (hla_bpoly d00_1.2))
    have h2 := (l1Norm_add_le _ _).trans (Nat.add_le_add h1 (hla_bpoly d00_2.2))
    dsimp only [a00]; omega
  have hlta20 : l1Norm ta20 ≤ L := by have := hlta_bpoly d20.2; dsimp only [ta20]; omega
  have hlta11 : l1Norm ta11 ≤ L := by have := hlta_bpoly d11.2; dsimp only [ta11]; omega
  have hlta02 : l1Norm ta02 ≤ L := by have := hlta_bpoly d02.2; dsimp only [ta02]; omega
  have hlta10 : l1Norm ta10 ≤ L := by
    have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hlta_bpoly d10_0.2) (hlta_bpoly d10_1.2))
    dsimp only [ta10]; omega
  have hlta01 : l1Norm ta01 ≤ L := by
    have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hlta_bpoly d01_0.2) (hlta_bpoly d01_1.2))
    dsimp only [ta01]; omega
  have hlta00 : l1Norm ta00 ≤ L := by
    have h1 := (l1Norm_add_le _ _).trans (Nat.add_le_add (hlta_bpoly d00_0.2) (hlta_bpoly d00_1.2))
    have h2 := (l1Norm_add_le _ _).trans (Nat.add_le_add h1 (hlta_bpoly d00_2.2))
    dsimp only [ta00]; omega
  -- Bounds on `c_tp2_1`, `c_tptz_1`, `c_tz2_1`
  set M1 := pow2_180
  set M2 := pow2_180 * pow2_180
  have h1_le_M1 : 1 ≤ M1 := by dsimp only [M1]; rw [pow2_180_eq]; exact Nat.one_le_pow 180 2 (by decide)
  have h1_le_M2 : 1 ≤ M2 := Nat.mul_le_mul h1_le_M1 h1_le_M1
  have hM1_le_M2 : M1 ≤ M2 := Nat.le_mul_of_pos_left M1 h1_le_M1
  have hL_le_M2L : L ≤ M2 * L := Nat.le_mul_of_pos_left L h1_le_M2
  have hM1L_le_M2L : M1 * L ≤ M2 * L := Nat.mul_le_mul_right L hM1_le_M2
  have hdeg_ctp2 : ∀ m ∈ td.c_tp2_1.support, m 1 ≤ 14 := by
    unfold c_tp2_1
    refine degQ_add_le (degQ_sub_le ?_ ?_) (degQ_mul_le bAp.1 bAp.1)
    · rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (degQ_sub_le
        (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 0 bAp.1) (by decide)))
        (degQ_C_mul_le _ (degQ_X0_pow_mul_le 7 (degQ_mono (D₂ := 14) bAp.1 (by decide))))))
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 6 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 1 bAp.1) (by decide)))
  have hdeg_ctptz : ∀ m ∈ td.c_tptz_1.support, m 1 ≤ 14 := by
    unfold c_tptz_1
    refine degQ_add_le (degQ_sub_le ?_ ?_) (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := 14) (degQ_mul_le bAp.1 bAz.1) (by decide)))
    · rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (degQ_sub_le
        (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 0 bAz.1) (by decide)))
        (degQ_C_mul_le _ (degQ_X0_pow_mul_le 9 (degQ_mono (D₂ := 14) bAz.1 (by decide))))))
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 1 bAz.1) (by decide)))
  have hdeg_ctz2 : ∀ m ∈ td.c_tz2_1.support, m 1 ≤ 14 := by
    unfold c_tz2_1
    refine degQ_add_le (degQ_C_mul_le _ (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 1 bAz.1) (by decide))))
      (degQ_X0_pow_mul_le 4 (degQ_mono (D₂ := 14) (degQ_mul_le bAz.1 bAz.1) (by decide)))
  have hl_ctp2 : l1Norm td.c_tp2_1 ≤ 12 * M2 := by
    unfold c_tp2_1
    have t1 : l1Norm (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv -
        MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv))) ≤ 9 * M2 := by
      rw [neg_mul, l1Norm_neg, l1Norm_C_mul]
      have hs := l1Norm_sub_le (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv)
        (MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv))
      have ha : l1Norm (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv) ≤ M1 :=
        (l1Norm_X0_pow_mul_le 8 _).trans bAp.2.2.1
      have hb1 : l1Norm (MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv)) ≤ 8 * M1 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 8 ((l1Norm_X0_pow_mul_le 7 _).trans bAp.2.1)
      have hsub : l1Norm (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv -
          MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv)) ≤ 9 * M1 := by omega
      calc td.D_tau.natAbs * l1Norm _ ≤ M1 * (9 * M1) := Nat.mul_le_mul hD_le hsub
        _ = 9 * M2 := by dsimp only [M2]; ring
    have t2 : l1Norm (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.Ap_mv)) ≤ 2 * M2 := by
      rw [l1Norm_C_mul, Int.natAbs_mul]
      have h2D : (2 : ℤ).natAbs * td.D_tau.natAbs ≤ 2 * M1 := Nat.mul_le_mul_left 2 hD_le
      have hq := (l1Norm_X0_pow_mul_le 6 _).trans bAp.2.2.2.1
      calc (2 : ℤ).natAbs * td.D_tau.natAbs * l1Norm _ ≤ (2 * M1) * M1 := Nat.mul_le_mul h2D hq
        _ = 2 * M2 := by dsimp only [M2]; ring
    have t3 : l1Norm (td.Ap_mv * td.Ap_mv) ≤ M2 := (l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 bAp.2.1)
    have h1 := l1Norm_sub_le (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv -
      MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv)))
      (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.Ap_mv))
    have h2 := l1Norm_add_le (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv -
      MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv)) -
      MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.Ap_mv)) (td.Ap_mv * td.Ap_mv)
    omega
  have hl_ctptz : l1Norm td.c_tptz_1 ≤ 10 * M2 := by
    unfold c_tptz_1
    have t1 : l1Norm (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv -
        MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv))) ≤ 7 * M2 := by
      rw [neg_mul, l1Norm_neg, l1Norm_C_mul]
      have hs := l1Norm_sub_le (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv)
        (MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv))
      have ha : l1Norm (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv) ≤ M1 :=
        (l1Norm_X0_pow_mul_le 10 _).trans bAz.2.2.1
      have hb1 : l1Norm (MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv)) ≤ 6 * M1 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 6 ((l1Norm_X0_pow_mul_le 9 _).trans bAz.2.1)
      have hsub : l1Norm (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv -
          MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv)) ≤ 7 * M1 := by omega
      calc td.D_tau.natAbs * l1Norm _ ≤ M1 * (7 * M1) := Nat.mul_le_mul hD_le hsub
        _ = 7 * M2 := by dsimp only [M2]; ring
    have t2 : l1Norm (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.Az_mv)) ≤ 2 * M2 := by
      rw [l1Norm_C_mul, Int.natAbs_mul]
      have h2D : (2 : ℤ).natAbs * td.D_tau.natAbs ≤ 2 * M1 := Nat.mul_le_mul_left 2 hD_le
      have hq := (l1Norm_X0_pow_mul_le 8 _).trans bAz.2.2.2.1
      calc (2 : ℤ).natAbs * td.D_tau.natAbs * l1Norm _ ≤ (2 * M1) * M1 := Nat.mul_le_mul h2D hq
        _ = 2 * M2 := by dsimp only [M2]; ring
    have t3 : l1Norm (MvPolynomial.X 0 ^ 2 * (td.Ap_mv * td.Az_mv)) ≤ M2 :=
      (l1Norm_X0_pow_mul_le 2 _).trans ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 bAz.2.1))
    have h1 := l1Norm_sub_le (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv -
      MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv)))
      (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.Az_mv))
    have h2 := l1Norm_add_le (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv -
      MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv)) -
      MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.Az_mv))
      (MvPolynomial.X 0 ^ 2 * (td.Ap_mv * td.Az_mv))
    omega
  have hl_ctz2 : l1Norm td.c_tz2_1 ≤ 2 * M2 := by
    unfold c_tz2_1
    have t1 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 1 td.Az_mv)) ≤ M2 := by
      rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 10 _).trans bAz.2.2.2.1)
    have t2 : l1Norm (MvPolynomial.X 0 ^ 4 * (td.Az_mv * td.Az_mv)) ≤ M2 :=
      (l1Norm_X0_pow_mul_le 4 _).trans ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 bAz.2.1))
    have h1 := l1Norm_add_le (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 1 td.Az_mv))
      (MvPolynomial.X 0 ^ 4 * (td.Az_mv * td.Az_mv))
    omega
  -- Define the 6 cleared invariance slot polynomials in `MvPolynomial (Fin 2) ℤ`
  set s20 : MvPolynomial (Fin 2) ℤ := ta20 - MvPolynomial.X 0 ^ 22 * a20
  set s11 : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.C 4 * ta20 - MvPolynomial.X 0 ^ 2 * ta11 - MvPolynomial.X 0 ^ 24 * a11
  set s02 : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.C 4 * ta20 - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11) +
    MvPolynomial.X 0 ^ 4 * ta02 - MvPolynomial.X 0 ^ 26 * a02
  set s10 : MvPolynomial (Fin 2) ℤ :=
    -MvPolynomial.C 2 * (td.Ap_mv * ta20) - MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 30 * a10)
  set s01 : MvPolynomial (Fin 2) ℤ :=
    (-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20 +
    (MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11 +
    MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
    MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10) +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01)
  set s00 : MvPolynomial (Fin 2) ℤ :=
    td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)) +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)) +
    MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00) -
    MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 38 * a00)
  -- Unpack computable Kronecker checks `hfix`
  unfold checkFixesOp at hfix
  simp only [Bool.and_eq_true, beq_iff_eq] at hfix
  rcases hfix with ⟨⟨⟨⟨⟨e20, e11⟩, e02⟩, e10⟩, e01⟩, e00⟩
  have hM2L : 100 * (M2 * L) < KRON_M := by
    rw [← Nat.mul_assoc]; exact tau_norm_bound_lt_KRON_M
  -- Helper: evaluate `a_ij` and `ta_ij` at `(KRON_BX, KRON_BQ)`
  have hev_a20 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a20 = bpolyEval KRON_BX KRON_BQ op.c20 :=
    (bpolyEval_eq_eval _ _ _).symm
  have hev_a11 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a11 = bpolyEval KRON_BX KRON_BQ op.c11 :=
    (bpolyEval_eq_eval _ _ _).symm
  have hev_a02 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a02 = bpolyEval KRON_BX KRON_BQ op.c02 :=
    (bpolyEval_eq_eval _ _ _).symm
  have hev_a10 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a10 =
      bpolyEval KRON_BX KRON_BQ op.c10_0 + bpolyEval KRON_BX KRON_BQ op.c10_1 := by
    simp only [a10, map_add, bpolyEval_eq_eval]
  have hev_a01 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a01 =
      bpolyEval KRON_BX KRON_BQ op.c01_0 + bpolyEval KRON_BX KRON_BQ op.c01_1 := by
    simp only [a01, map_add, bpolyEval_eq_eval]
  have hev_a00 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a00 =
      bpolyEval KRON_BX KRON_BQ op.c00_0 + bpolyEval KRON_BX KRON_BQ op.c00_1 +
      bpolyEval KRON_BX KRON_BQ op.c00_2 := by
    simp only [a00, map_add, bpolyEval_eq_eval]
  have hev_ta20 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta20 = bpolyEvalT 22 KRON_BX KRON_BQ op.c20 :=
    (bpolyEvalT_eq_eval 22 _ _ _ d20.1).symm
  have hev_ta11 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta11 = bpolyEvalT 22 KRON_BX KRON_BQ op.c11 :=
    (bpolyEvalT_eq_eval 22 _ _ _ d11.1).symm
  have hev_ta02 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta02 = bpolyEvalT 22 KRON_BX KRON_BQ op.c02 :=
    (bpolyEvalT_eq_eval 22 _ _ _ d02.1).symm
  have hev_ta10 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta10 =
      bpolyEvalT 22 KRON_BX KRON_BQ op.c10_0 + bpolyEvalT 22 KRON_BX KRON_BQ op.c10_1 := by
    simp only [ta10, map_add, bpolyEvalT_eq_eval 22 _ _ _ d10_0.1, bpolyEvalT_eq_eval 22 _ _ _ d10_1.1]
  have hev_ta01 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta01 =
      bpolyEvalT 22 KRON_BX KRON_BQ op.c01_0 + bpolyEvalT 22 KRON_BX KRON_BQ op.c01_1 := by
    simp only [ta01, map_add, bpolyEvalT_eq_eval 22 _ _ _ d01_0.1, bpolyEvalT_eq_eval 22 _ _ _ d01_1.1]
  have hev_ta00 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta00 =
      bpolyEvalT 22 KRON_BX KRON_BQ op.c00_0 + bpolyEvalT 22 KRON_BX KRON_BQ op.c00_1 +
      bpolyEvalT 22 KRON_BX KRON_BQ op.c00_2 := by
    simp only [ta00, map_add, bpolyEvalT_eq_eval 22 _ _ _ d00_0.1,
               bpolyEvalT_eq_eval 22 _ _ _ d00_1.1, bpolyEvalT_eq_eval 22 _ _ _ d00_2.1]
  have hev_Ap : MvPolynomial.eval ![KRON_BX, KRON_BQ] td.Ap_mv = bpolyEval KRON_BX KRON_BQ td.Ap_bp :=
    (bpolyEval_eq_eval _ _ _).symm
  have hev_Az : MvPolynomial.eval ![KRON_BX, KRON_BQ] td.Az_mv = bpolyEval KRON_BX KRON_BQ td.Az_bp :=
    (bpolyEval_eq_eval _ _ _).symm
  have hev_Apx : MvPolynomial.eval ![KRON_BX, KRON_BQ] (mvDeriv 0 td.Ap_mv) =
      bpolyEval KRON_BX KRON_BQ (bpolyDx td.Ap_bp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dx]; rfl
  have hev_Apq : MvPolynomial.eval ![KRON_BX, KRON_BQ] (mvDeriv 1 td.Ap_mv) =
      bpolyEval KRON_BX KRON_BQ (bpolyDq td.Ap_bp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dq]; rfl
  have hev_Azx : MvPolynomial.eval ![KRON_BX, KRON_BQ] (mvDeriv 0 td.Az_mv) =
      bpolyEval KRON_BX KRON_BQ (bpolyDx td.Az_bp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dx]; rfl
  have hev_Azq : MvPolynomial.eval ![KRON_BX, KRON_BQ] (mvDeriv 1 td.Az_mv) =
      bpolyEval KRON_BX KRON_BQ (bpolyDq td.Az_bp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dq]; rfl
  -- Prove all 6 slot polynomials vanish identically in `MvPolynomial (Fin 2) ℤ`!
  have hs20 : s20 = 0 := by
    apply mvPoly2_eq_zero_of_kron s20
    · exact degQ_sub_le (degQ_mono (D₂ := KRON_DQ) hdta20 (by decide))
        (degQ_X0_pow_mul_le 22 (degQ_mono (D₂ := KRON_DQ) hda20 (by decide)))
    · have := l1Norm_sub_le ta20 (MvPolynomial.X 0 ^ 22 * a20)
      have := (l1Norm_X0_pow_mul_le 22 a20).trans hla20
      dsimp only [s20]; omega
    · simp only [s20, map_sub, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
                 hev_ta20, hev_a20]
      rw [← e20]; ring
  have hs11 : s11 = 0 := by
    apply mvPoly2_eq_zero_of_kron s11
    · exact degQ_sub_le (degQ_sub_le (degQ_C_mul_le _ (degQ_mono (D₂ := KRON_DQ) hdta20 (by decide)))
        (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := KRON_DQ) hdta11 (by decide))))
        (degQ_X0_pow_mul_le 24 (degQ_mono (D₂ := KRON_DQ) hda11 (by decide)))
    · have t1 : l1Norm (MvPolynomial.C 4 * ta20) ≤ 4 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 4 hlta20
      have t2 := (l1Norm_X0_pow_mul_le 2 ta11).trans hlta11
      have t3 := (l1Norm_X0_pow_mul_le 24 a11).trans hla11
      have h1 := l1Norm_sub_le (MvPolynomial.C 4 * ta20) (MvPolynomial.X 0 ^ 2 * ta11)
      have h2 := l1Norm_sub_le (MvPolynomial.C 4 * ta20 - MvPolynomial.X 0 ^ 2 * ta11)
        (MvPolynomial.X 0 ^ 24 * a11)
      dsimp only [s11]; omega
    · simp only [s11, map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
                 Matrix.cons_val_zero, hev_ta20, hev_ta11, hev_a11]
      rw [← e11]; ring
  have hs02 : s02 = 0 := by
    apply mvPoly2_eq_zero_of_kron s02
    · exact degQ_sub_le (degQ_add_le (degQ_sub_le (degQ_C_mul_le _ (degQ_mono (D₂ := KRON_DQ) hdta20 (by decide)))
        (degQ_C_mul_le _ (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := KRON_DQ) hdta11 (by decide)))))
        (degQ_X0_pow_mul_le 4 (degQ_mono (D₂ := KRON_DQ) hdta02 (by decide))))
        (degQ_X0_pow_mul_le 26 (degQ_mono (D₂ := KRON_DQ) hda02 (by decide)))
    · have t1 : l1Norm (MvPolynomial.C 4 * ta20) ≤ 4 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 4 hlta20
      have t2 : l1Norm (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11)) ≤ 2 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 2 _).trans hlta11)
      have t3 := (l1Norm_X0_pow_mul_le 4 ta02).trans hlta02
      have t4 := (l1Norm_X0_pow_mul_le 26 a02).trans hla02
      have h1 := l1Norm_sub_le (MvPolynomial.C 4 * ta20) (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11))
      have h2 := l1Norm_add_le (MvPolynomial.C 4 * ta20 - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11))
        (MvPolynomial.X 0 ^ 4 * ta02)
      have h3 := l1Norm_sub_le (MvPolynomial.C 4 * ta20 - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11) +
        MvPolynomial.X 0 ^ 4 * ta02) (MvPolynomial.X 0 ^ 26 * a02)
      dsimp only [s02]; omega
    · simp only [s02, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
                 Matrix.cons_val_zero, hev_ta20, hev_ta11, hev_ta02, hev_a02]
      rw [← e02]; ring
  have hs10 : s10 = 0 := by
    apply mvPoly2_eq_zero_of_kron s10
    · refine degQ_sub_le (degQ_sub_le (degQ_sub_le ?_ ?_) ?_) ?_
      · rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (degQ_mono (D₂ := KRON_DQ) (degQ_mul_le bAp.1 hdta20) (by decide)))
      · exact degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := KRON_DQ) (degQ_mul_le bAz.1 hdta11) (by decide))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := KRON_DQ) hdta10 (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 30 (degQ_mono (D₂ := KRON_DQ) hda10 (by decide)))
    · have t1 : l1Norm (-MvPolynomial.C 2 * (td.Ap_mv * ta20)) ≤ 2 * (M1 * L) := by
        rw [neg_mul, l1Norm_neg, l1Norm_C_mul]
        exact Nat.mul_le_mul_left 2 ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 hlta20))
      have t2 : l1Norm (MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11)) ≤ M1 * L :=
        (l1Norm_X0_pow_mul_le 2 _).trans ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 hlta11))
      have t3 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10)) ≤ M1 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 8 _).trans hlta10)
      have t4 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 30 * a10)) ≤ M1 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 30 _).trans hla10)
      have h1 := l1Norm_sub_le (-MvPolynomial.C 2 * (td.Ap_mv * ta20)) (MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11))
      have h2 := l1Norm_sub_le (-MvPolynomial.C 2 * (td.Ap_mv * ta20) - MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11))
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10))
      have h3 := l1Norm_sub_le (-MvPolynomial.C 2 * (td.Ap_mv * ta20) - MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11) -
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10))
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 30 * a10))
      have hML : 5 * (M1 * L) ≤ 100 * (M2 * L) := by omega
      dsimp only [s10]; omega
    · simp only [s10, map_sub, map_mul, map_neg, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
                 Matrix.cons_val_zero, hev_Ap, hev_Az, hev_ta20, hev_ta11, hev_ta10, hev_a10]
      rw [← e10]; ring
  have hs01 : s01 = 0 := by
    apply mvPoly2_eq_zero_of_kron s01
    · refine degQ_sub_le (degQ_add_le (degQ_sub_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_) ?_) ?_
      · refine degQ_mono (D₂ := KRON_DQ) (degQ_mul_le (degQ_sub_le ?_ (degQ_C_mul_le _ bAp.1)) hdta20) (by decide)
        rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (by
          have h1 : ∀ m ∈ (MvPolynomial.X (0 : Fin 2) ^ 7 * (1 : MvPolynomial (Fin 2) ℤ)).support, m 1 ≤ 7 :=
            degQ_X0_pow_mul_le 7 (by simp)
          simpa using h1))
      · refine degQ_mono (D₂ := KRON_DQ) (degQ_mul_le (degQ_sub_le (degQ_X0_pow_mul_le 2 bAp.1)
          (degQ_C_mul_le _ (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := 7) bAz.1 (by decide))))) hdta11) (by decide)
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 4 (degQ_mono (D₂ := KRON_DQ) (degQ_mul_le bAz.1 hdta02) (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := KRON_DQ) hdta10 (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := KRON_DQ) hdta01 (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 32 (degQ_mono (D₂ := KRON_DQ) hda01 (by decide)))
    · have t1 : l1Norm ((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 -
          MvPolynomial.C 4 * td.Ap_mv) * ta20) ≤ 8 * (M1 * L) := by
        have hX7 : l1Norm (MvPolynomial.X (0 : Fin 2) ^ 7) ≤ 1 := by
          have h1 : l1Norm (1 : MvPolynomial (Fin 2) ℤ) = 1 := by
            change l1Norm (MvPolynomial.C 1) = 1; rw [l1Norm_C]; rfl
          have := l1Norm_X0_pow_mul_le 7 (1 : MvPolynomial (Fin 2) ℤ)
          rw [mul_one, h1] at this; exact this
        have ha1 : l1Norm (-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7) ≤ 4 * M1 := by
          rw [neg_mul, l1Norm_neg, l1Norm_C_mul, Int.natAbs_mul]
          have : (4 : ℤ).natAbs * td.D_tau.natAbs ≤ 4 * M1 := Nat.mul_le_mul_left 4 hD_le
          exact (Nat.mul_le_mul this hX7).trans (by omega)
        have ha2 : l1Norm (MvPolynomial.C 4 * td.Ap_mv) ≤ 4 * M1 := by
          rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 4 bAp.2.1
        have hsub : l1Norm (-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 -
            MvPolynomial.C 4 * td.Ap_mv) ≤ 8 * M1 := by
          have := l1Norm_sub_le (-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7)
            (MvPolynomial.C 4 * td.Ap_mv)
          omega
        calc l1Norm _ ≤ (8 * M1) * L := (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hsub hlta20)
          _ = 8 * (M1 * L) := by ring
      have t2 : l1Norm ((MvPolynomial.X 0 ^ 2 * td.Ap_mv -
          MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11) ≤ 3 * (M1 * L) := by
        have ha1 := (l1Norm_X0_pow_mul_le 2 td.Ap_mv).trans bAp.2.1
        have ha2 : l1Norm (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) ≤ 2 * M1 := by
          rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 2 _).trans bAz.2.1)
        have hsub : l1Norm (MvPolynomial.X 0 ^ 2 * td.Ap_mv -
            MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) ≤ 3 * M1 := by
          have := l1Norm_sub_le (MvPolynomial.X 0 ^ 2 * td.Ap_mv)
            (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv))
          omega
        calc l1Norm _ ≤ (3 * M1) * L := (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hsub hlta11)
          _ = 3 * (M1 * L) := by ring
      have t3 : l1Norm (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02))) ≤ 2 * (M1 * L) := by
        rw [l1Norm_C_mul]
        exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 4 _).trans
          ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 hlta02)))
      have t4 : l1Norm (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10)) ≤ 2 * (M1 * L) := by
        rw [l1Norm_C_mul, Int.natAbs_mul]
        have h2D : (2 : ℤ).natAbs * td.D_tau.natAbs ≤ 2 * M1 := Nat.mul_le_mul_left 2 hD_le
        calc _ ≤ (2 * M1) * L := Nat.mul_le_mul h2D ((l1Norm_X0_pow_mul_le 8 _).trans hlta10)
          _ = 2 * (M1 * L) := by ring
      have t5 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01)) ≤ M1 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 10 _).trans hlta01)
      have t6 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01)) ≤ M1 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 32 _).trans hla01)
      have h1 := l1Norm_add_le ((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20)
        ((MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11)
      have h2 := l1Norm_add_le (((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20) +
        ((MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11))
        (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)))
      have h3 := l1Norm_sub_le (((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20) +
        ((MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11) +
        MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)))
        (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10))
      have h4 := l1Norm_add_le (((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20) +
        ((MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11) +
        MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
        MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10))
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01))
      have h5 := l1Norm_sub_le (((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20) +
        ((MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11) +
        MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
        MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10) +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01))
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01))
      have hML : 17 * (M1 * L) ≤ 100 * (M2 * L) := by omega
      dsimp only [s01]; omega
    · simp only [s01, map_sub, map_add, map_mul, map_neg, map_pow, MvPolynomial.eval_X,
                 MvPolynomial.eval_C, Matrix.cons_val_zero, hev_Ap, hev_Az,
                 hev_ta20, hev_ta11, hev_ta02, hev_ta10, hev_ta01, hev_a01]
      rw [← e01]; ring
  have hs00 : s00 = 0 := by
    apply mvPoly2_eq_zero_of_kron s00
    · refine degQ_sub_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · exact degQ_mono (D₂ := KRON_DQ) (degQ_mul_le hdeg_ctp2 hdta20) (by decide)
      · exact degQ_mono (D₂ := KRON_DQ) (degQ_mul_le hdeg_ctptz hdta11) (by decide)
      · exact degQ_mono (D₂ := KRON_DQ) (degQ_mul_le hdeg_ctz2 hdta02) (by decide)
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := KRON_DQ) (degQ_mul_le bAp.1 hdta10) (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := KRON_DQ) (degQ_mul_le bAz.1 hdta01) (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 16 (degQ_mono (D₂ := KRON_DQ) hdta00 (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 38 (degQ_mono (D₂ := KRON_DQ) hda00 (by decide)))
    · have t1 : l1Norm (td.c_tp2_1 * ta20) ≤ 12 * (M2 * L) := by
        rw [← Nat.mul_assoc]; exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hl_ctp2 hlta20)
      have t2 : l1Norm (td.c_tptz_1 * ta11) ≤ 10 * (M2 * L) := by
        rw [← Nat.mul_assoc]; exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hl_ctptz hlta11)
      have t3 : l1Norm (td.c_tz2_1 * ta02) ≤ 2 * (M2 * L) := by
        rw [← Nat.mul_assoc]; exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hl_ctz2 hlta02)
      have t4 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10))) ≤ M2 * L := by
        rw [l1Norm_C_mul]
        calc td.D_tau.natAbs * l1Norm _ ≤ M1 * (M1 * L) :=
              Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 8 _).trans
                ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 hlta10)))
          _ = M2 * L := by dsimp only [M2]; ring
      have t5 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01))) ≤ M2 * L := by
        rw [l1Norm_C_mul]
        calc td.D_tau.natAbs * l1Norm _ ≤ M1 * (M1 * L) :=
              Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 10 _).trans
                ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 hlta01)))
          _ = M2 * L := by dsimp only [M2]; ring
      have hD2 : (td.D_tau * td.D_tau).natAbs ≤ M2 := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul hD_le hD_le
      have t6 : l1Norm (MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00)) ≤ M2 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD2 ((l1Norm_X0_pow_mul_le 16 _).trans hlta00)
      have t7 : l1Norm (MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 38 * a00)) ≤ M2 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD2 ((l1Norm_X0_pow_mul_le 38 _).trans hla00)
      have h1 := l1Norm_add_le (td.c_tp2_1 * ta20) (td.c_tptz_1 * ta11)
      have h2 := l1Norm_add_le (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11) (td.c_tz2_1 * ta02)
      have h3 := l1Norm_add_le (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02)
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)))
      have h4 := l1Norm_add_le (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)))
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)))
      have h5 := l1Norm_add_le (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)) +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)))
        (MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00))
      have h6 := l1Norm_sub_le (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)) +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)) +
        MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00))
        (MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 38 * a00))
      dsimp only [s00]; omega
    · simp only [s00, c_tp2_1, c_tptz_1, c_tz2_1, map_sub, map_add, map_mul, map_neg, map_pow,
                 MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero,
                 hev_Ap, hev_Az, hev_Apx, hev_Apq, hev_Azx, hev_Azq,
                 hev_ta20, hev_ta11, hev_ta02, hev_ta10, hev_ta01, hev_ta00, hev_a00]
      rw [← e00]; ring
  exact ⟨hs20, hs11, hs02, hs10, hs01, hs00⟩

/-- **Exact Invariance Soundness Theorem:**
    If `td.boundOk = true`, `op.boundOk = true`, `td.checkWeyl = true`, and `td.checkFixesOp = true`,
    then `tildeTau (embedInvX (op.toWeyl_Q D)) = embedInvX (op.toWeyl_Q D)` in `WeylA2InvX ℚ`! -/
theorem fixes_formalQuadOp_of_kron {td : TildeTauData} {op : FormalQuadOp} {D : ℤ}
    (hb : td.boundOk = true) (hop : op.boundOk = true)
    (hw : td.checkWeyl KRON_BX KRON_BQ = true)
    (hfix : td.checkFixesOp KRON_BX KRON_BQ op = true) :
    td.toAlgHom hb hw (WeylA2Param.embedInvX (op.toWeyl_Q D)) =
    WeylA2Param.embedInvX (op.toWeyl_Q D) := by
  have hb' := hb
  unfold boundOk at hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  have hD : (td.D_tau : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb'.1.1.1
  have hop' := hop
  unfold FormalQuadOp.boundOk at hop'
  simp only [Bool.and_eq_true] at hop'
  rcases hop' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h20, h11⟩, h02⟩, h10_0⟩, h01_0⟩, h00_0⟩, h10_1⟩, h01_1⟩, h00_1⟩, h00_2⟩
  have extract_deg : ∀ {p : BPoly}, bpolySlotBoundOk p 23 pow2_477 = true → bpolyMaxQDeg p ≤ 23 :=
    fun h => by unfold bpolySlotBoundOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1
  have d20 := extract_deg h20; have d11 := extract_deg h11; have d02 := extract_deg h02
  have d10_0 := extract_deg h10_0; have d01_0 := extract_deg h01_0; have d00_0 := extract_deg h00_0
  have d10_1 := extract_deg h10_1; have d01_1 := extract_deg h01_1; have d00_1 := extract_deg h00_1
  have d00_2 := extract_deg h00_2
  set a20 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c20
  set a11 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c11
  set a02 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c02
  set a10 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c10_0 + bpolyToMv op.c10_1
  set a01 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c01_0 + bpolyToMv op.c01_1
  set a00 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c00_0 + bpolyToMv op.c00_1 + bpolyToMv op.c00_2
  set ta20 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c20
  set ta11 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c11
  set ta02 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c02
  set ta10 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c10_0 + tauShiftBpoly 22 op.c10_1
  set ta01 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c01_0 + tauShiftBpoly 22 op.c01_1
  set ta00 : MvPolynomial (Fin 2) ℤ :=
    tauShiftBpoly 22 op.c00_0 + tauShiftBpoly 22 op.c00_1 + tauShiftBpoly 22 op.c00_2
  set s20 : MvPolynomial (Fin 2) ℤ := ta20 - MvPolynomial.X 0 ^ 22 * a20
  set s11 : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.C 4 * ta20 - MvPolynomial.X 0 ^ 2 * ta11 - MvPolynomial.X 0 ^ 24 * a11
  set s02 : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.C 4 * ta20 - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11) +
    MvPolynomial.X 0 ^ 4 * ta02 - MvPolynomial.X 0 ^ 26 * a02
  set s10 : MvPolynomial (Fin 2) ℤ :=
    -MvPolynomial.C 2 * (td.Ap_mv * ta20) - MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 30 * a10)
  set s01 : MvPolynomial (Fin 2) ℤ :=
    (-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20 +
    (MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11 +
    MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
    MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10) +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01)
  set s00 : MvPolynomial (Fin 2) ℤ :=
    td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)) +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)) +
    MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00) -
    MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 38 * a00)
  rcases fixes_slots_zero_of_kron hb hop hfix with ⟨hs20, hs11, hs02, hs10, hs01, hs00⟩
  change s20 = 0 at hs20; change s11 = 0 at hs11; change s02 = 0 at hs02
  change s10 = 0 at hs10; change s01 = 0 at hs01; change s00 = 0 at hs00
  -- Now translate `s20 = s11 = s02 = s10 = s01 = s00 = 0` directly into `τ(embedInvX (op.toWeyl_Q D)) = embedInvX (op.toWeyl_Q D)`!
  set τ := td.toAlgHom hb hw
  -- Express `embedInvX (op.toWeyl_Q D)` cleanly in `WeylA2InvX ℚ`
  have hOp_eq : WeylA2Param.embedInvX (op.toWeyl_Q D) =
      algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (D : ℚ)) * (
        mvToWeylInvX_Q a20 * (WeylA2InvXParam.P * WeylA2InvXParam.P) +
        mvToWeylInvX_Q a11 * (WeylA2InvXParam.P * WeylA2InvXParam.Z) +
        mvToWeylInvX_Q a02 * (WeylA2InvXParam.Z * WeylA2InvXParam.Z) +
        mvToWeylInvX_Q a10 * WeylA2InvXParam.P +
        mvToWeylInvX_Q a01 * WeylA2InvXParam.Z +
        mvToWeylInvX_Q a00) := by
    unfold FormalQuadOp.toWeyl_Q
    have hev1 : evalFormalAt (1 : ℚ) (op.toWeylFormal_Q D) =
        algebraMap ℚ (WeylA2 ℚ) ((1 : ℚ) / (D : ℚ)) * castWeylIntToQ 1 ((op.toMv 1).toWeyl 1) :=
      FormalQuadOp.evalFormalAt_toWeylFormal_Q D 1 op
    rw [hev1]
    unfold MvQuadOp.toWeyl FormalQuadOp.toMv
    have hP : (WeylA2Param.embedInvX : WeylA2 ℚ →ₐ[ℚ] WeylA2InvX ℚ) (castWeylIntToQ 1 WeylA2Param.P) =
        WeylA2InvXParam.P := by simp [castWeylIntToQ, WeylA2Param.P, WeylA2InvXParam.P, PolyMonom4.toMonom4]
    have hZ : (WeylA2Param.embedInvX : WeylA2 ℚ →ₐ[ℚ] WeylA2InvX ℚ) (castWeylIntToQ 1 WeylA2Param.Z) =
        WeylA2InvXParam.Z := by simp [castWeylIntToQ, WeylA2Param.Z, WeylA2InvXParam.Z, PolyMonom4.toMonom4]
    have hmv : ∀ f : MvPolynomial (Fin 2) ℤ,
        (WeylA2Param.embedInvX : WeylA2 ℚ →ₐ[ℚ] WeylA2InvX ℚ) (castWeylIntToQ 1 (mvToWeyl 1 f)) =
        mvToWeylInvX_Q f := fun _ => rfl
    rw [map_mul, AlgHom.commutes]
    apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (D : ℚ)) * ·)
    simp only [a20, a11, a02, a10, a01, a00, map_add, map_mul, hP, hZ, hmv, map_one, one_mul]
  rw [hOp_eq, map_mul, AlgHom.commutes]
  apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (D : ℚ)) * ·)
  -- Apply τ to the 6 terms using `toAlgHom_bpolyToMv_inv 22` and `tp_sq_normal`, `tp_mul_tz_normal`, `tz_sq_normal`
  have ht20 : τ (mvToWeylInvX_Q a20) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 :=
    td.toAlgHom_bpolyToMv_inv hb hw 22 op.c20 d20
  have ht11 : τ (mvToWeylInvX_Q a11) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 :=
    td.toAlgHom_bpolyToMv_inv hb hw 22 op.c11 d11
  have ht02 : τ (mvToWeylInvX_Q a02) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02 :=
    td.toAlgHom_bpolyToMv_inv hb hw 22 op.c02 d02
  have ht10 : τ (mvToWeylInvX_Q a10) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10 := by
    simp only [a10, ta10, map_add, mul_add]
    rw [td.toAlgHom_bpolyToMv_inv hb hw 22 op.c10_0 d10_0,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c10_1 d10_1]
  have ht01 : τ (mvToWeylInvX_Q a01) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta01 := by
    simp only [a01, ta01, map_add, mul_add]
    rw [td.toAlgHom_bpolyToMv_inv hb hw 22 op.c01_0 d01_0,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c01_1 d01_1]
  have ht00 : τ (mvToWeylInvX_Q a00) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta00 := by
    simp only [a00, ta00, map_add, mul_add]
    rw [td.toAlgHom_bpolyToMv_inv hb hw 22 op.c00_0 d00_0,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c00_1 d00_1,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c00_2 d00_2]
  -- Helper: collect powers of `Xinv` and `mvToWeylInvX_Q` cleanly!
  have hmv_Xinv : ∀ (m n : ℕ) (f g : MvPolynomial (Fin 2) ℤ),
      (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ m * mvToWeylInvX_Q f *
        (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q g) =
      WeylA2InvXParam.Xinv ^ (m + n) * mvToWeylInvX_Q (f * g) := fun m n f g => by
    rw [map_mul, mul_assoc, ← mul_assoc (mvToWeylInvX_Q f), ← Xinv_pow_comm_mvToWeylInvX,
        ← mul_assoc (WeylA2InvXParam.Xinv ^ m), ← mul_assoc (WeylA2InvXParam.Xinv ^ m),
        ← pow_add, mul_assoc]
  have hmv_Xinv_alg : ∀ (m n : ℕ) (c : ℚ) (f g : MvPolynomial (Fin 2) ℤ),
      (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ m * mvToWeylInvX_Q f *
        (algebraMap ℚ _ c * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q g)) =
      algebraMap ℚ _ c * (WeylA2InvXParam.Xinv ^ (m + n) * mvToWeylInvX_Q (f * g)) := fun m n c f g => by
    rw [mul_alg_mul, hmv_Xinv]
  have hXinv_pow_alg : ∀ (m n : ℕ) (c : ℚ) (f : MvPolynomial (Fin 2) ℤ),
      (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ m * mvToWeylInvX_Q f *
        (algebraMap ℚ _ c * WeylA2InvXParam.Xinv ^ n) =
      algebraMap ℚ _ c * (WeylA2InvXParam.Xinv ^ (m + n) * mvToWeylInvX_Q f) := fun m n c f => by
    have := hmv_Xinv_alg m n c f 1
    simpa using this
  -- Prove each of the 6 PBW slot differences vanishes from `hs20..hs00`!
  have hslot20 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 = mvToWeylInvX_Q a20 := by
    apply sub_eq_zero.mp
    have h0 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q s20 = 0 := by rw [hs20, map_zero, mul_zero]
    rw [← h0]
    simp only [s20, map_sub, map_mul, map_pow, mvToWeylInvX_Q_X0, mul_sub]
    rw [← mul_assoc, Xinv_pow_mul_X_pow, one_mul]
  have hslot11 :
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 * (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 2) +
      (-(WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11)) = mvToWeylInvX_Q a11 := by
    apply sub_eq_zero.mp
    have h0 : WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q s11 = 0 := by rw [hs11, map_zero, mul_zero]
    rw [← h0, hXinv_pow_alg]
    conv_rhs =>
      simp only [s11, map_sub, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0, Int.cast_ofNat,
                 mul_sub]
      rw [mul_alg_mul,
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 24), Xinv_pow_mul_X_pow_cancel (by decide),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 24), Xinv_pow_mul_X_pow, one_mul]
    set u1 := algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q ta20)
    set u2 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11
    set u3 := mvToWeylInvX_Q a11
    abel
  have hslot02 :
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 * (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 4) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 * (-(algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02 = mvToWeylInvX_Q a02 := by
    apply sub_eq_zero.mp
    have h0 : WeylA2InvXParam.Xinv ^ 26 * mvToWeylInvX_Q s02 = 0 := by rw [hs02, map_zero, mul_zero]
    rw [← h0, mul_neg, hXinv_pow_alg, hXinv_pow_alg]
    conv_rhs =>
      simp only [s02, map_sub, map_add, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 Int.cast_ofNat, mul_sub, mul_add]
      rw [mul_alg_mul,
          Xinv_pow_mul_alg_X_pow 26 2 (by decide),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 26), Xinv_pow_mul_X_pow_cancel (by decide),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 26), Xinv_pow_mul_X_pow, one_mul]
    set u1 := algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 26 * mvToWeylInvX_Q ta20)
    set u2 := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q ta11)
    set u3 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02
    set u4 := mvToWeylInvX_Q a02
    abel
  have hslot10 :
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 * (-(algebraMap ℚ _ 2 * td.Ap_el)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 * (-td.Az_el) +
      (-(WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10)) = mvToWeylInvX_Q a10 := by
    apply sub_eq_zero.mp
    have h0 : td.invD * (WeylA2InvXParam.Xinv ^ 30 * mvToWeylInvX_Q s10) = 0 := by
      rw [hs10, map_zero, mul_zero, mul_zero]
    rw [← h0]
    have h1 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 * (-(algebraMap ℚ _ 2 * td.Ap_el)) =
        -(td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta20)))) := by
      unfold Ap_el
      rw [mul_neg, mul_invD_mul, mul_invD_mul, hmv_Xinv_alg, mul_comm ta20, map_mul]
    have h2 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 * (-td.Az_el) =
        -(td.invD * (WeylA2InvXParam.Xinv ^ 28 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta11))) := by
      unfold Az_el
      rw [mul_neg, mul_invD_mul, hmv_Xinv, mul_comm ta11, map_mul]
    rw [h1, h2]
    have hD_l : ∀ u : WeylA2InvX ℚ,
        td.invD * (algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) * u) = u := fun u => by
      rw [← mul_assoc, invD_mul_D td hD, one_mul]
    conv_rhs =>
      simp only [s10, map_sub, map_mul, map_neg, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 Int.cast_ofNat, neg_mul, mul_sub, mul_neg]
      rw [mul_alg_mul (c := 2),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 30) (WeylA2InvXParam.X ^ 2), Xinv_pow_mul_X_pow_cancel (by decide),
          Xinv_pow_mul_alg_X_pow 30 8 (by decide), Xinv_pow_mul_alg_X_pow 30 30 (by decide),
          pow_zero, one_mul]
      simp only [hD_l]
    set u1 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta20)))
    set u2 := td.invD * (WeylA2InvXParam.Xinv ^ 28 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta11))
    set u3 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10
    set u4 := mvToWeylInvX_Q a10
    abel
  have hslot01 :
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 *
        (-(algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 3) -
          algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 *
        (td.Ap_el - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02 * (algebraMap ℚ _ 2 * td.Az_el) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10 * (-(algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta01 = mvToWeylInvX_Q a01 := by
    apply sub_eq_zero.mp
    have h0 : td.invD * (WeylA2InvXParam.Xinv ^ 32 * mvToWeylInvX_Q s01) = 0 := by
      rw [hs01, map_zero, mul_zero, mul_zero]
    rw [← h0]
    have hp1 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 *
        (algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) =
        td.invD * (algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 32 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta20))) := by
      unfold Ap_el
      rw [mul_invD_mul, mul_invD_mul, mul_invD_mul]
      apply congrArg (td.invD * ·)
      rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add, hmv_Xinv_alg, mul_comm ta20, map_mul]
    have hp2 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 * td.Ap_el =
        td.invD * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta11)) := by
      unfold Ap_el
      rw [mul_invD_mul, hmv_Xinv, mul_comm ta11, map_mul]
    have hp3 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 *
        (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el)) =
        td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta11))) := by
      unfold Az_el
      rw [mul_invD_mul, mul_invD_mul, mul_invD_mul]
      apply congrArg (td.invD * ·)
      rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add, hmv_Xinv_alg, mul_comm ta11, map_mul]
    have hp4 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02 * (algebraMap ℚ _ 2 * td.Az_el) =
        td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 28 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta02))) := by
      unfold Az_el
      rw [mul_invD_mul, mul_invD_mul, hmv_Xinv_alg, mul_comm ta02, map_mul]
    simp only [mul_sub, mul_neg]
    rw [hXinv_pow_alg, hp1, hp2, hp3, hp4, hXinv_pow_alg]
    -- Expand `s01` cleanly using commutativity in `MvPolynomial (Fin 2) ℤ`
    have hs01_exp : s01 =
        -MvPolynomial.C (4 * td.D_tau) * (MvPolynomial.X 0 ^ 7 * ta20) -
        MvPolynomial.C 4 * (td.Ap_mv * ta20) +
        MvPolynomial.X 0 ^ 2 * (td.Ap_mv * ta11) -
        MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11)) +
        MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
        MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10) +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01) -
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01) := by
      dsimp only [s01]; ring
    have h4D : td.invD * ((algebraMap ℚ (WeylA2InvX ℚ) 4 * algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ)) *
        (WeylA2InvXParam.Xinv ^ 25 * mvToWeylInvX_Q ta20)) =
        algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 25 * mvToWeylInvX_Q ta20) := by
      rw [← map_mul, mul_comm (4 : ℚ), map_mul, ← mul_assoc td.invD, ← mul_assoc td.invD, invD_mul_D td hD, one_mul]
    have h2D : td.invD * ((algebraMap ℚ (WeylA2InvX ℚ) 2 * algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ)) *
        (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q ta10)) =
        algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q ta10) := by
      rw [← map_mul, mul_comm (2 : ℚ), map_mul, ← mul_assoc td.invD, ← mul_assoc td.invD, invD_mul_D td hD, one_mul]
    have hD_l : ∀ u : WeylA2InvX ℚ,
        td.invD * (algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) * u) = u := fun u => by
      rw [← mul_assoc, invD_mul_D td hD, one_mul]
    conv_rhs =>
      rw [hs01_exp]
      simp only [map_sub, map_add, map_mul, map_neg, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 Int.cast_ofNat, neg_mul, mul_sub, mul_add, mul_neg]
      rw [Xinv_pow_mul_alg2_X_pow 32 7 (by decide),
          mul_alg_mul (c := 4),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 32) (WeylA2InvXParam.X ^ 2), Xinv_pow_mul_X_pow_cancel (by decide),
          Xinv_pow_mul_alg_X_pow 32 2 (by decide), Xinv_pow_mul_alg_X_pow 32 4 (by decide),
          Xinv_pow_mul_alg2_X_pow 32 8 (by decide), Xinv_pow_mul_alg_X_pow 32 10 (by decide),
          Xinv_pow_mul_alg_X_pow 32 32 (by decide), pow_zero, one_mul, h4D, h2D]
      simp only [hD_l]
    set u1 := algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 25 * mvToWeylInvX_Q ta20)
    set u2 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 32 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta20)))
    set u3 := td.invD * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta11))
    set u4 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta11)))
    set u5 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 28 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta02)))
    set u6 := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q ta10)
    set u7 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta01
    set u8 := mvToWeylInvX_Q a01
    abel
  have hslot00 :
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 *
        ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tp2_1)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 *
        ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tptz_1)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02 *
        ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tz2_1)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10 * td.Ap_el +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta01 * td.Az_el +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta00 = mvToWeylInvX_Q a00 := by
    apply sub_eq_zero.mp
    have h0 : (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 38 * mvToWeylInvX_Q s00) = 0 := by
      rw [hs00, map_zero, mul_zero, mul_zero]
    rw [← h0]
    have pull_invD2 : ∀ (f g : MvPolynomial (Fin 2) ℤ),
        WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q f *
          ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q g)) =
        (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 38 * (mvToWeylInvX_Q g * mvToWeylInvX_Q f)) := fun f g => by
      rw [mul_assoc td.invD td.invD, mul_invD_mul, mul_invD_mul, ← mul_assoc td.invD td.invD,
          hmv_Xinv, mul_comm f g, map_mul]
    have hp4 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10 * td.Ap_el =
        td.invD * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta10)) := by
      unfold Ap_el
      rw [mul_invD_mul, hmv_Xinv, mul_comm ta10, map_mul]
    have hp5 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta01 * td.Az_el =
        td.invD * (WeylA2InvXParam.Xinv ^ 28 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta01)) := by
      unfold Az_el
      rw [mul_invD_mul, hmv_Xinv, mul_comm ta01, map_mul]
    rw [pull_invD2, pull_invD2, pull_invD2, hp4, hp5]
    have hD2_cancel : (td.invD * td.invD) *
        (algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) * algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ)) = 1 := by
      rw [← mul_assoc, invD_sq_mul_D td hD, invD_mul_D td hD]
    have hD2_l : ∀ u : WeylA2InvX ℚ,
        (td.invD * td.invD) * (algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) * u) = td.invD * u := fun u => by
      rw [← mul_assoc, invD_sq_mul_D td hD]
    have hD2_c : ∀ u : WeylA2InvX ℚ,
        (td.invD * td.invD) *
          ((algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) * algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ)) * u) = u :=
      fun u => by rw [← mul_assoc, hD2_cancel, one_mul]
    conv_rhs =>
      simp only [s00, map_sub, map_add, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 mul_sub, mul_add]
      rw [Xinv_pow_mul_alg_X_pow 38 8 (by decide), Xinv_pow_mul_alg_X_pow 38 10 (by decide),
          Xinv_pow_mul_alg2_X_pow 38 16 (by decide), Xinv_pow_mul_alg2_X_pow 38 38 (by decide),
          pow_zero, one_mul]
      simp only [hD2_l, hD2_c]
  -- Assemble all 6 terms of `τ(...)` using `tp_sq_normal`, `tp_mul_tz_normal`, `tz_sq_normal`, `tp`, `tz`!
  simp only [map_add, map_mul, ht20, ht11, ht02, ht10, ht01, ht00,
             τ, td.toAlgHom_P hb hw, td.toAlgHom_Z hb hw]
  rw [td.tp_sq_normal hD, td.tp_mul_tz_normal hD, td.tz_sq_normal hD]
  have htp_rw : td.tp = -WeylA2InvXParam.P +
      (-(algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2)) * WeylA2InvXParam.Z + td.Ap_el := by
    unfold tp
    rw [sub_eq_add_neg, neg_mul, ← mul_assoc]
  rw [htp_rw]
  unfold tz
  rw [← hslot20, ← hslot11, ← hslot02, ← hslot10, ← hslot01, ← hslot00]
  have hassemble : ∀ {R : Type} [Ring R]
      (T20 T11 T02 T10 T01 T00 mPP mPZ mZZ mP mZ k4X2 k4X4 k2X2 k2Ap k2Az kZ20 kZ11 c20 c11 c02 ap az : R),
      T20 * (mPP + k4X2 * mPZ + k4X4 * mZZ + (-k2Ap) * mP + kZ20 * mZ + c20) +
      T11 * (-mPZ + (-k2X2) * mZZ + (-az) * mP + kZ11 * mZ + c11) +
      T02 * (mZZ + k2Az * mZ + c02) +
      T10 * (-mP + (-k2X2) * mZ + ap) +
      T01 * (mZ + az) +
      T00 =
      T20 * mPP +
      (T20 * k4X2 + -T11) * mPZ +
      (T20 * k4X4 + T11 * (-k2X2) + T02) * mZZ +
      (T20 * (-k2Ap) + T11 * (-az) + -T10) * mP +
      (T20 * kZ20 + T11 * kZ11 + T02 * k2Az + T10 * (-k2X2) + T01) * mZ +
      (T20 * c20 + T11 * c11 + T02 * c02 + T10 * ap + T01 * az + T00) := by
    intro R _ T20 T11 T02 T10 T01 T00 mPP mPZ mZZ mP mZ k4X2 k4X4 k2X2 k2Ap k2Az kZ20 kZ11 c20 c11 c02 ap az
    simp only [mul_add, mul_neg, add_mul, neg_mul, mul_assoc]
    abel
  exact hassemble (R := WeylA2InvX ℚ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end

end TildeTauData

end TildeTauBridge

end DC2Minimal.PBW
