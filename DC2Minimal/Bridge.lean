module

public import DC2Minimal.Spec
public import DC2Minimal.MainDisproofAndClassical

@[expose] public section

/-!
# Canonical Equivalence Bridge Between Universal `RingQuot` and PBW `WeylA2`

This module constructs the canonical `R`-algebra isomorphisms:
- `weylA2ParamEquiv : DC2Minimal.WeylA2Param R ħ ≃ₐ[R] DC2Minimal.PBW.WeylA2Param R ħ`
- `weylA2InvXParamEquiv : DC2Minimal.WeylA2InvXParam R ħ ≃ₐ[R] DC2Minimal.PBW.WeylA2InvXParam R ħ`

and transports all kernel-verified results from `DC2Minimal.PBW` to the clean universal
the public theorem statements in `DC2Minimal`.
-/

namespace DC2Minimal.Bridge

universe u v

open DC2Minimal

/-! ### Section 1: Canonical `AlgEquiv` for `WeylA2Param` -/

noncomputable def toPBW (R : Type u) [CommRing R] (ħ : R) :
    WeylA2Param R ħ →ₐ[R] PBW.WeylA2Param R ħ :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun
        | .X => PBW.WeylA2Param.X
        | .Q => PBW.WeylA2Param.Q
        | .P => PBW.WeylA2Param.P
        | .Z => PBW.WeylA2Param.Z),
      fun _ _ h => by
        cases h with
        | bracket_P_X => simpa using (PBW.WeylA2Param.bracket_P_X (R := R) (ħ := ħ))
        | bracket_Z_Q => simpa using (PBW.WeylA2Param.bracket_Z_Q (R := R) (ħ := ħ))
        | comm_X_Q => simpa using (PBW.WeylA2Param.comm_X_Q (R := R) (ħ := ħ))
        | comm_P_Z => simpa using (PBW.WeylA2Param.comm_P_Z (R := R) (ħ := ħ))
        | comm_P_Q => simpa using (PBW.WeylA2Param.comm_P_Q (R := R) (ħ := ħ))
        | comm_Z_X => simpa using (PBW.WeylA2Param.comm_Z_X (R := R) (ħ := ħ))⟩

@[simp] lemma toPBW_X (R : Type u) [CommRing R] (ħ : R) :
    toPBW R ħ WeylA2Param.X = PBW.WeylA2Param.X := by
  simp [toPBW, WeylA2Param.X]

@[simp] lemma toPBW_Q (R : Type u) [CommRing R] (ħ : R) :
    toPBW R ħ WeylA2Param.Q = PBW.WeylA2Param.Q := by
  simp [toPBW, WeylA2Param.Q]

@[simp] lemma toPBW_P (R : Type u) [CommRing R] (ħ : R) :
    toPBW R ħ WeylA2Param.P = PBW.WeylA2Param.P := by
  simp [toPBW, WeylA2Param.P]

@[simp] lemma toPBW_Z (R : Type u) [CommRing R] (ħ : R) :
    toPBW R ħ WeylA2Param.Z = PBW.WeylA2Param.Z := by
  simp [toPBW, WeylA2Param.Z]

lemma weylRel_gens (R : Type u) [CommRing R] (ħ : R) :
    PBW.WeylA2InvXParam.WeylRelationsParam ħ
      (WeylA2Param.X : WeylA2Param R ħ) WeylA2Param.Q WeylA2Param.P WeylA2Param.Z :=
  { bracket_P_X := by
      simpa [WeylA2Param.P, WeylA2Param.X] using
        RingQuot.mkAlgHom_rel R (WeylRel.bracket_P_X (R := R) (ħ := ħ))
    bracket_Z_Q := by
      simpa [WeylA2Param.Z, WeylA2Param.Q] using
        RingQuot.mkAlgHom_rel R (WeylRel.bracket_Z_Q (R := R) (ħ := ħ))
    comm_X_Q := by
      simpa [WeylA2Param.X, WeylA2Param.Q] using
        RingQuot.mkAlgHom_rel R (WeylRel.comm_X_Q (R := R) (ħ := ħ))
    comm_P_Z := by
      simpa [WeylA2Param.P, WeylA2Param.Z] using
        RingQuot.mkAlgHom_rel R (WeylRel.comm_P_Z (R := R) (ħ := ħ))
    comm_P_Q := by
      simpa [WeylA2Param.P, WeylA2Param.Q] using
        RingQuot.mkAlgHom_rel R (WeylRel.comm_P_Q (R := R) (ħ := ħ))
    comm_Z_X := by
      simpa [WeylA2Param.Z, WeylA2Param.X] using
        RingQuot.mkAlgHom_rel R (WeylRel.comm_Z_X (R := R) (ħ := ħ)) }

noncomputable def fromPBW (R : Type u) [CommRing R] (ħ : R) :
    PBW.WeylA2Param R ħ →ₐ[R] WeylA2Param R ħ :=
  PBW.WeylA2Param.liftWeylA2Param
    WeylA2Param.X WeylA2Param.Q WeylA2Param.P WeylA2Param.Z (weylRel_gens R ħ)

@[simp] lemma fromPBW_X (R : Type u) [CommRing R] (ħ : R) :
    fromPBW R ħ PBW.WeylA2Param.X = WeylA2Param.X :=
  PBW.WeylA2Param.liftWeylA2Param_X _ _ _ _ _

@[simp] lemma fromPBW_Q (R : Type u) [CommRing R] (ħ : R) :
    fromPBW R ħ PBW.WeylA2Param.Q = WeylA2Param.Q :=
  PBW.WeylA2Param.liftWeylA2Param_Q _ _ _ _ _

@[simp] lemma fromPBW_P (R : Type u) [CommRing R] (ħ : R) :
    fromPBW R ħ PBW.WeylA2Param.P = WeylA2Param.P :=
  PBW.WeylA2Param.liftWeylA2Param_P _ _ _ _ _

@[simp] lemma fromPBW_Z (R : Type u) [CommRing R] (ħ : R) :
    fromPBW R ħ PBW.WeylA2Param.Z = WeylA2Param.Z :=
  PBW.WeylA2Param.liftWeylA2Param_Z _ _ _ _ _

lemma fromPBW_comp_toPBW (R : Type u) [CommRing R] (ħ : R) :
    (fromPBW R ħ).comp (toPBW R ħ) = AlgHom.id R (WeylA2Param R ħ) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext g
  cases g <;> simp [WeylA2Param.X, WeylA2Param.Q, WeylA2Param.P, WeylA2Param.Z, toPBW]

lemma toPBW_comp_fromPBW (R : Type u) [CommRing R] (ħ : R) :
    (toPBW R ħ).comp (fromPBW R ħ) = AlgHom.id R (PBW.WeylA2Param R ħ) := by
  apply PBW.WeylA2Param.algHom_ext_gens <;> simp

@[simp] lemma toPBW_fromPBW (R : Type u) [CommRing R] (ħ : R) (x : PBW.WeylA2Param R ħ) :
    toPBW R ħ (fromPBW R ħ x) = x :=
  AlgHom.congr_fun (toPBW_comp_fromPBW R ħ) x

@[simp] lemma fromPBW_toPBW (R : Type u) [CommRing R] (ħ : R) (x : WeylA2Param R ħ) :
    fromPBW R ħ (toPBW R ħ x) = x :=
  AlgHom.congr_fun (fromPBW_comp_toPBW R ħ) x

noncomputable def weylA2ParamEquiv (R : Type u) [CommRing R] (ħ : R) :
    WeylA2Param R ħ ≃ₐ[R] PBW.WeylA2Param R ħ :=
  AlgEquiv.ofAlgHom (toPBW R ħ) (fromPBW R ħ)
    (toPBW_comp_fromPBW R ħ) (fromPBW_comp_toPBW R ħ)

/-! ### Section 2: Canonical `AlgEquiv` for `WeylA2InvXParam` -/

noncomputable def toPBWInvX (R : Type u) [CommRing R] (ħ : R) :
    WeylA2InvXParam R ħ →ₐ[R] PBW.WeylA2InvXParam R ħ :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun
        | .X => PBW.WeylA2InvXParam.X
        | .Xinv => PBW.WeylA2InvXParam.Xinv
        | .Q => PBW.WeylA2InvXParam.Q
        | .P => PBW.WeylA2InvXParam.P
        | .Z => PBW.WeylA2InvXParam.Z),
      fun _ _ h => by
        cases h with
        | bracket_P_X => simpa using (PBW.WeylA2InvXParam.bracket_P_X (R := R) (ħ := ħ))
        | bracket_Z_Q => simpa using (PBW.WeylA2InvXParam.bracket_Z_Q (R := R) (ħ := ħ))
        | comm_X_Q => simpa using (PBW.WeylA2InvXParam.comm_X_Q (R := R) (ħ := ħ))
        | comm_P_Z => simpa using (PBW.WeylA2InvXParam.comm_P_Z (R := R) (ħ := ħ))
        | comm_P_Q => simpa using (PBW.WeylA2InvXParam.comm_P_Q (R := R) (ħ := ħ))
        | comm_Z_X => simpa using (PBW.WeylA2InvXParam.comm_Z_X (R := R) (ħ := ħ))
        | mul_X_Xinv => simpa using (PBW.WeylA2InvXParam.X_mul_Xinv (R := R) (ħ := ħ))
        | mul_Xinv_X => simpa using (PBW.WeylA2InvXParam.Xinv_mul_X (R := R) (ħ := ħ))⟩

@[simp] lemma toPBWInvX_X (R : Type u) [CommRing R] (ħ : R) :
    toPBWInvX R ħ WeylA2InvXParam.X = PBW.WeylA2InvXParam.X := by
  simp [toPBWInvX, WeylA2InvXParam.X]

@[simp] lemma toPBWInvX_Xinv (R : Type u) [CommRing R] (ħ : R) :
    toPBWInvX R ħ WeylA2InvXParam.Xinv = PBW.WeylA2InvXParam.Xinv := by
  simp [toPBWInvX, WeylA2InvXParam.Xinv]

@[simp] lemma toPBWInvX_Q (R : Type u) [CommRing R] (ħ : R) :
    toPBWInvX R ħ WeylA2InvXParam.Q = PBW.WeylA2InvXParam.Q := by
  simp [toPBWInvX, WeylA2InvXParam.Q]

@[simp] lemma toPBWInvX_P (R : Type u) [CommRing R] (ħ : R) :
    toPBWInvX R ħ WeylA2InvXParam.P = PBW.WeylA2InvXParam.P := by
  simp [toPBWInvX, WeylA2InvXParam.P]

@[simp] lemma toPBWInvX_Z (R : Type u) [CommRing R] (ħ : R) :
    toPBWInvX R ħ WeylA2InvXParam.Z = PBW.WeylA2InvXParam.Z := by
  simp [toPBWInvX, WeylA2InvXParam.Z]

lemma weylInvXRel_gens (R : Type u) [CommRing R] (ħ : R) :
    PBW.WeylA2InvXParam.WeylRelationsParam ħ
      (WeylA2InvXParam.X : WeylA2InvXParam R ħ) WeylA2InvXParam.Q
      WeylA2InvXParam.P WeylA2InvXParam.Z :=
  { bracket_P_X := by
      simpa [WeylA2InvXParam.P, WeylA2InvXParam.X] using
        RingQuot.mkAlgHom_rel R (WeylInvXRel.bracket_P_X (R := R) (ħ := ħ))
    bracket_Z_Q := by
      simpa [WeylA2InvXParam.Z, WeylA2InvXParam.Q] using
        RingQuot.mkAlgHom_rel R (WeylInvXRel.bracket_Z_Q (R := R) (ħ := ħ))
    comm_X_Q := by
      simpa [WeylA2InvXParam.X, WeylA2InvXParam.Q] using
        RingQuot.mkAlgHom_rel R (WeylInvXRel.comm_X_Q (R := R) (ħ := ħ))
    comm_P_Z := by
      simpa [WeylA2InvXParam.P, WeylA2InvXParam.Z] using
        RingQuot.mkAlgHom_rel R (WeylInvXRel.comm_P_Z (R := R) (ħ := ħ))
    comm_P_Q := by
      simpa [WeylA2InvXParam.P, WeylA2InvXParam.Q] using
        RingQuot.mkAlgHom_rel R (WeylInvXRel.comm_P_Q (R := R) (ħ := ħ))
    comm_Z_X := by
      simpa [WeylA2InvXParam.Z, WeylA2InvXParam.X] using
        RingQuot.mkAlgHom_rel R (WeylInvXRel.comm_Z_X (R := R) (ħ := ħ)) }

noncomputable def fromPBWInvX (R : Type u) [CommRing R] (ħ : R) :
    PBW.WeylA2InvXParam R ħ →ₐ[R] WeylA2InvXParam R ħ :=
  PBW.WeylA2InvXParam.liftWeylA2InvXParam
    WeylA2InvXParam.X WeylA2InvXParam.Xinv WeylA2InvXParam.Q WeylA2InvXParam.P WeylA2InvXParam.Z
    (by simpa [WeylA2InvXParam.X, WeylA2InvXParam.Xinv] using
      RingQuot.mkAlgHom_rel R (WeylInvXRel.mul_X_Xinv (R := R) (ħ := ħ)))
    (by simpa [WeylA2InvXParam.X, WeylA2InvXParam.Xinv] using
      RingQuot.mkAlgHom_rel R (WeylInvXRel.mul_Xinv_X (R := R) (ħ := ħ)))
    (weylInvXRel_gens R ħ)

@[simp] lemma fromPBWInvX_X (R : Type u) [CommRing R] (ħ : R) :
    fromPBWInvX R ħ PBW.WeylA2InvXParam.X = WeylA2InvXParam.X :=
  PBW.WeylA2InvXParam.liftWeylA2InvXParam_X _ _ _ _ _ _ _ _

@[simp] lemma fromPBWInvX_Xinv (R : Type u) [CommRing R] (ħ : R) :
    fromPBWInvX R ħ PBW.WeylA2InvXParam.Xinv = WeylA2InvXParam.Xinv :=
  PBW.WeylA2InvXParam.liftWeylA2InvXParam_Xinv _ _ _ _ _ _ _ _

@[simp] lemma fromPBWInvX_Q (R : Type u) [CommRing R] (ħ : R) :
    fromPBWInvX R ħ PBW.WeylA2InvXParam.Q = WeylA2InvXParam.Q :=
  PBW.WeylA2InvXParam.liftWeylA2InvXParam_Q _ _ _ _ _ _ _ _

@[simp] lemma fromPBWInvX_P (R : Type u) [CommRing R] (ħ : R) :
    fromPBWInvX R ħ PBW.WeylA2InvXParam.P = WeylA2InvXParam.P :=
  PBW.WeylA2InvXParam.liftWeylA2InvXParam_P _ _ _ _ _ _ _ _

@[simp] lemma fromPBWInvX_Z (R : Type u) [CommRing R] (ħ : R) :
    fromPBWInvX R ħ PBW.WeylA2InvXParam.Z = WeylA2InvXParam.Z :=
  PBW.WeylA2InvXParam.liftWeylA2InvXParam_Z _ _ _ _ _ _ _ _

lemma fromPBWInvX_comp_toPBWInvX (R : Type u) [CommRing R] (ħ : R) :
    (fromPBWInvX R ħ).comp (toPBWInvX R ħ) = AlgHom.id R (WeylA2InvXParam R ħ) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext g
  cases g <;> simp [WeylA2InvXParam.X, WeylA2InvXParam.Xinv, WeylA2InvXParam.Q,
    WeylA2InvXParam.P, WeylA2InvXParam.Z, toPBWInvX]

lemma toPBWInvX_comp_fromPBWInvX (R : Type u) [CommRing R] (ħ : R) :
    (toPBWInvX R ħ).comp (fromPBWInvX R ħ) = AlgHom.id R (PBW.WeylA2InvXParam R ħ) := by
  apply PBW.WeylA2InvXParam.algHom_ext_gens <;> simp

@[simp] lemma toPBWInvX_fromPBWInvX (R : Type u) [CommRing R] (ħ : R) (x : PBW.WeylA2InvXParam R ħ) :
    toPBWInvX R ħ (fromPBWInvX R ħ x) = x :=
  AlgHom.congr_fun (toPBWInvX_comp_fromPBWInvX R ħ) x

@[simp] lemma fromPBWInvX_toPBWInvX (R : Type u) [CommRing R] (ħ : R) (x : WeylA2InvXParam R ħ) :
    fromPBWInvX R ħ (toPBWInvX R ħ x) = x :=
  AlgHom.congr_fun (fromPBWInvX_comp_toPBWInvX R ħ) x

noncomputable def weylA2InvXParamEquiv (R : Type u) [CommRing R] (ħ : R) :
    WeylA2InvXParam R ħ ≃ₐ[R] PBW.WeylA2InvXParam R ħ :=
  AlgEquiv.ofAlgHom (toPBWInvX R ħ) (fromPBWInvX R ħ)
    (toPBWInvX_comp_fromPBWInvX R ħ) (fromPBWInvX_comp_toPBWInvX R ħ)

/-! ### Section 3: Compatibility of `embedInvX`, `evalFormalAtOne`, `pbwEval`, and `mvXQToWeyl` -/

lemma toPBWInvX_embedInvX (R : Type u) [CommRing R] (ħ : R) (a : WeylA2Param R ħ) :
    toPBWInvX R ħ (embedInvX a) = PBW.WeylA2Param.embedInvX (toPBW R ħ a) := by
  have hcomp : (toPBWInvX R ħ).comp embedInvX = PBW.WeylA2Param.embedInvX.comp (toPBW R ħ) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    ext g
    cases g <;> simp [embedInvX, toPBW, toPBWInvX, WeylA2InvXParam.X, WeylA2InvXParam.Q,
      WeylA2InvXParam.P, WeylA2InvXParam.Z]
  exact AlgHom.congr_fun hcomp a

lemma toPBW_evalFormalAtOne (K : Type u) [Field K] [CharZero K] (A : WeylA2Formal K) :
    toPBW K 1 (evalFormalAtOne K A) =
    PBW.evalFormalAtOneK K (toPBW (Polynomial K) Polynomial.X A) := by
  have hring : (toPBW K 1).toRingHom.comp (evalFormalAtOne K) =
      (PBW.evalFormalAtOneK K).comp (toPBW (Polynomial K) Polynomial.X).toRingHom := by
    apply RingQuot.ringQuot_ext
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hmk : ∀ z : FreeAlgebra (Polynomial K) WeylGen,
        RingQuot.mkRingHom (WeylRel (Polynomial K) Polynomial.X) z =
        RingQuot.mkAlgHom (Polynomial K) (WeylRel (Polynomial K) Polynomial.X) z :=
      fun z => (RingHom.congr_fun
        (RingQuot.mkAlgHom_coe (Polynomial K) (WeylRel (Polynomial K) Polynomial.X)) z).symm
    rw [hmk]
    induction x using FreeAlgebra.induction with
    | grade0 p =>
      have hl : evalFormalAtOne K (algebraMap (Polynomial K) (WeylA2Formal K) p) =
          algebraMap K (WeylA2 K) (p.eval 1) := by
        simp [evalFormalAtOne]
      have hr : PBW.evalFormalAtOneK K (algebraMap (Polynomial K) (PBW.WeylA2Formal K) p) =
          algebraMap K (PBW.WeylA2 K) (p.eval 1) := by
        change PBW.WeylA2Param.mapBaseHom (Polynomial.evalRingHom (1 : K)) _
          (PBW.WeylA2Param.single PBW.PolyMonom4.one p) =
          PBW.WeylA2Param.single PBW.PolyMonom4.one (p.eval 1)
        rw [PBW.WeylA2Param.mapBaseHom_single]
        rfl
      rw [AlgHom.commutes, hl, AlgHom.commutes, AlgHom.commutes, hr]
    | grade1 g =>
      cases g <;>
        simp [evalFormalAtOne, toPBW, WeylA2Param.X, WeylA2Param.Q, WeylA2Param.P, WeylA2Param.Z,
          PBW.evalFormalAtOneK, PBW.WeylA2Param.X, PBW.WeylA2Param.Q, PBW.WeylA2Param.P,
          PBW.WeylA2Param.Z]
    | add a b ha hb =>
      simp only [map_add] at ha hb ⊢; rw [ha, hb]
    | mul a b ha hb =>
      simp only [map_mul] at ha hb ⊢; rw [ha, hb]
  exact RingHom.congr_fun hring A

/-- Bijection between `DC2Minimal.PolyMonom4` and `DC2Minimal.PBW.PolyMonom4`. -/
def polyMonomEquiv : PolyMonom4 ≃ PBW.PolyMonom4 where
  toFun m := ⟨m.ax, m.bq, m.cp, m.dz⟩
  invFun m := ⟨m.ax, m.bq, m.cp, m.dz⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma toPBW_pbwEval {K : Type u} [CommRing K] (c : PolyMonom4 →₀ K) :
    toPBW K 1 (pbwEval c) = ⟨c.mapDomain polyMonomEquiv⟩ := by
  unfold pbwEval Finsupp.sum
  rw [map_sum]
  have hterm : ∀ m : PolyMonom4,
      toPBW K 1 (algebraMap K (WeylA2 K) (c m) *
        WeylA2Param.X ^ m.ax * WeylA2Param.Q ^ m.bq * WeylA2Param.P ^ m.cp * WeylA2Param.Z ^ m.dz) =
      PBW.WeylA2Param.single (polyMonomEquiv m) (c m) := by
    intro m
    simp only [map_mul, map_pow, AlgHom.commutes, toPBW_X, toPBW_Q, toPBW_P, toPBW_Z]
    exact (PBW.WeylA2Param.single_eq_gen_prod (ħ := (1 : K)) (polyMonomEquiv m) (c m)).symm
  simp_rw [hterm]
  apply PBW.WeylA2Param.ext
  intro u
  rw [PBW.WeylA2Param.toFinsupp_sum, Finsupp.finsetSum_apply]
  have hmap : (c.mapDomain polyMonomEquiv) u = c (polyMonomEquiv.symm u) := by
    rw [Finsupp.mapDomain_equiv_apply]
  rw [hmap]
  by_cases hu : polyMonomEquiv.symm u ∈ c.support
  · rw [Finset.sum_eq_single (polyMonomEquiv.symm u)]
    · simp [PBW.WeylA2Param.single]
    · intro m _ hne
      simp only [PBW.WeylA2Param.single]
      refine Finsupp.single_eq_of_ne (fun heq => hne ?_)
      have := congrArg polyMonomEquiv.symm heq
      simpa using this.symm
    · intro hnot; exact absurd hu hnot
  · rw [Finsupp.notMem_support_iff.mp hu]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [PBW.WeylA2Param.single]
    refine Finsupp.single_eq_of_ne fun heq => hu ?_
    have : polyMonomEquiv.symm u = m := by
      have := congrArg polyMonomEquiv.symm heq
      simpa using this
    rwa [this]

lemma pbwEval_injective (K : Type u) [CommRing K] :
    Function.Injective (pbwEval (K := K)) := by
  intro c₁ c₂ h
  have h1 := congrArg (toPBW K 1) h
  rw [toPBW_pbwEval, toPBW_pbwEval] at h1
  have h2 : c₁.mapDomain polyMonomEquiv = c₂.mapDomain polyMonomEquiv :=
    congrArg PBW.WeylA2Param.toFinsupp h1
  ext m
  have h3 := congrArg (fun f => f (polyMonomEquiv m)) h2
  simpa [Finsupp.mapDomain_equiv_apply] using h3

lemma toPBW_mvXQToWeyl {K : Type u} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    toPBW K 1 (mvXQToWeyl P) = PBW.mvXQToWeyl P := by
  unfold mvXQToWeyl
  change toPBW K 1 (∑ m ∈ P.support,
    algebraMap K (WeylA2 K) (P.coeff m) * WeylA2Param.X ^ m 0 * WeylA2Param.Q ^ m 1) =
    P.coeff.sum fun m r => PBW.WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow, AlgHom.commutes, toPBW_X, toPBW_Q]
  have h := PBW.WeylA2Param.single_eq_gen_prod (R := K) (ħ := (1 : K)) ⟨m 0, m 1, 0, 0⟩ (P.coeff m)
  simpa using h.symm

/-! ### Section 4: Transported Witness Maps & Flagship Theorems -/

noncomputable def dc2End (K : Type u) [Field K] [CharZero K] :
    WeylA2 K →ₐ[K] WeylA2 K :=
  ((fromPBW K 1).comp (PBW.dc2CounterexampleEnd K)).comp (toPBW K 1)

noncomputable def dc2EndFormal (K : Type u) [Field K] [CharZero K] :
    WeylA2Formal K →ₐ[Polynomial K] WeylA2Formal K :=
  ((fromPBW (Polynomial K) Polynomial.X).comp (PBW.dc2CounterexampleEndFormal K)).comp
    (toPBW (Polynomial K) Polynomial.X)

noncomputable def tildeTauMap (K : Type u) [Field K] [CharZero K] :
    WeylA2InvX K →ₐ[K] WeylA2InvX K :=
  ((fromPBWInvX K 1).comp (PBW.tildeTau K)).comp (toPBWInvX K 1)

theorem dc2End_injective (K : Type u) [Field K] [CharZero K] :
    Function.Injective (dc2End K) := by
  change Function.Injective
    ((weylA2ParamEquiv K 1).symm ∘ PBW.dc2CounterexampleEnd K ∘ weylA2ParamEquiv K 1)
  exact (weylA2ParamEquiv K 1).symm.injective.comp
    ((PBW.dc2CounterexampleEnd_injective K).comp (weylA2ParamEquiv K 1).injective)

theorem dc2End_not_surjective (K : Type u) [Field K] [CharZero K] :
    (∀ a : WeylA2 K, dc2End K a ≠ WeylA2Param.X) ∧ ¬ Function.Surjective (dc2End K) := by
  have hX : ∀ a : WeylA2 K, dc2End K a ≠ WeylA2Param.X := by
    intro a ha
    have h1 := congrArg (toPBW K 1) ha
    simp only [dc2End, AlgHom.comp_apply, toPBW_X, toPBW_fromPBW] at h1
    exact (PBW.dc2CounterexampleEnd_not_surjective K).1 (toPBW K 1 a) h1
  refine ⟨hX, fun hsurj => ?_⟩
  rcases hsurj WeylA2Param.X with ⟨a, ha⟩
  exact hX a ha

theorem not_dc2 (K : Type u) [Field K] [CharZero K] : ¬ DixmierConjecture2 K := by
  intro hdc2
  exact (dc2End_not_surjective K).2 (hdc2 (dc2End K))

theorem not_jc4 (K : Type u) [Field K] [CharZero K] : ¬ JacobianConjecture4 K :=
  PBW.not_jacobian_conjecture_4 K

theorem not_pc2 (K : Type u) [Field K] [CharZero K] : ¬ PoissonConjecture2 K :=
  PBW.not_poisson_conjecture_2 K

theorem tildeTauMap_X (K : Type u) [Field K] [CharZero K] :
    tildeTauMap K WeylA2InvXParam.X = -WeylA2InvXParam.X := by
  simp only [tildeTauMap, AlgHom.comp_apply, toPBWInvX_X, PBW.tildeTau_X, map_neg, fromPBWInvX_X]

theorem tildeTauMap_involutive (K : Type u) [Field K] [CharZero K] :
    (tildeTauMap K).comp (tildeTauMap K) = AlgHom.id K (WeylA2InvX K) := by
  apply AlgHom.ext
  intro u
  simp only [AlgHom.comp_apply, AlgHom.id_apply, tildeTauMap, toPBWInvX_fromPBWInvX]
  have h2 : PBW.tildeTau K (PBW.tildeTau K (toPBWInvX K 1 u)) = toPBWInvX K 1 u :=
    AlgHom.congr_fun (PBW.tildeTau_involutive K) (toPBWInvX K 1 u)
  rw [h2, fromPBWInvX_toPBWInvX]

theorem dc2End_not_skewField_surjective (K : Type u) [Field K] [CharZero K]
    {D : Type v} [DivisionRing D] [Algebra K D]
    (j : WeylA2InvX K →ₐ[K] D) (τD : D →ₐ[K] D)
    (hjX : j WeylA2InvXParam.X ≠ 0)
    (hext : ∀ u : WeylA2InvX K, τD (j u) = j (tildeTauMap K u)) :
    (∀ u ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D),
      u⁻¹ ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    (∀ a : WeylA2 K,
      j (embedInvX (dc2End K a)) ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    j WeylA2InvXParam.X ∉ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
  let jPBW : PBW.WeylA2InvX K →ₐ[K] D := j.comp (fromPBWInvX K 1)
  have hjPBWX : jPBW PBW.WeylA2InvXParam.X ≠ 0 := by
    simpa [jPBW] using hjX
  have hextPBW : ∀ u : PBW.WeylA2InvX K, τD (jPBW u) = jPBW (PBW.tildeTau K u) := by
    intro u
    simp only [jPBW, AlgHom.comp_apply, hext, tildeTauMap, toPBWInvX_fromPBWInvX]
  rcases PBW.dc2CounterexampleEnd_not_skewField_surjective K jPBW τD hjPBWX hextPBW with
    ⟨hinv, him, hnot⟩
  refine ⟨hinv, ?_, by simpa [jPBW] using hnot⟩
  intro a
  have ha := him (toPBW K 1 a)
  have heq : j (embedInvX (dc2End K a)) =
      jPBW (PBW.WeylA2Param.embedInvX (PBW.dc2CounterexampleEnd K (toPBW K 1 a))) := by
    have h1 : toPBWInvX K 1 (embedInvX (dc2End K a)) =
        PBW.WeylA2Param.embedInvX (PBW.dc2CounterexampleEnd K (toPBW K 1 a)) := by
      rw [toPBWInvX_embedInvX]
      simp only [dc2End, AlgHom.comp_apply, toPBW_fromPBW]
    have h3 := congrArg (fromPBWInvX K 1) h1
    rw [fromPBWInvX_toPBWInvX] at h3
    simp only [jPBW, AlgHom.comp_apply, ← h3]
  rwa [heq]

theorem dc2EndFormal_eval_one (K : Type u) [Field K] [CharZero K] (A : WeylA2Formal K) :
    evalFormalAtOne K (dc2EndFormal K A) = dc2End K (evalFormalAtOne K A) := by
  apply (weylA2ParamEquiv K 1).injective
  change toPBW K 1 (evalFormalAtOne K (dc2EndFormal K A)) =
    toPBW K 1 (dc2End K (evalFormalAtOne K A))
  rw [toPBW_evalFormalAtOne]
  simp only [dc2EndFormal, dc2End, AlgHom.comp_apply, toPBW_fromPBW]
  rw [toPBW_evalFormalAtOne]
  have hcomm : ∀ B : PBW.WeylA2Formal K,
      PBW.evalFormalAtOneK K (PBW.dc2CounterexampleEndFormal K B) =
      PBW.dc2CounterexampleEnd K (PBW.evalFormalAtOneK K B) := by
    intro B
    have hX : PBW.evalFormalAtOneK K (PBW.dc2CounterexampleEndFormal K PBW.WeylA2Param.X) =
        PBW.dc2CounterexampleEnd K (PBW.evalFormalAtOneK K PBW.WeylA2Param.X) := by
      have h0 : PBW.evalFormalAtOneK K (PBW.WeylA2Param.X : PBW.WeylA2Formal K) = PBW.WeylA2Param.X := by
        simp [PBW.evalFormalAtOneK, PBW.WeylA2Param.X]
      rw [h0, PBW.dc2CounterexampleEndFormal, PBW.WeylA2Param.liftWeylA2Param_X,
          PBW.dc2CounterexampleEnd, PBW.WeylA2Param.liftWeylA2Param_X,
          PBW.XhatFormal, PBW.evalFormalAtOneK_ratCast, PBW.Xhat, PBW.Xhat_Q, PBW.Xhat_hbar,
          PBW.FormalQuadOp.toWeyl_Q]
    have hQ : PBW.evalFormalAtOneK K (PBW.dc2CounterexampleEndFormal K PBW.WeylA2Param.Q) =
        PBW.dc2CounterexampleEnd K (PBW.evalFormalAtOneK K PBW.WeylA2Param.Q) := by
      have h0 : PBW.evalFormalAtOneK K (PBW.WeylA2Param.Q : PBW.WeylA2Formal K) = PBW.WeylA2Param.Q := by
        simp [PBW.evalFormalAtOneK, PBW.WeylA2Param.Q]
      rw [h0, PBW.dc2CounterexampleEndFormal, PBW.WeylA2Param.liftWeylA2Param_Q,
          PBW.dc2CounterexampleEnd, PBW.WeylA2Param.liftWeylA2Param_Q,
          PBW.QhatFormal, PBW.evalFormalAtOneK_ratCast, PBW.Qhat, PBW.Qhat_Q, PBW.Qhat_hbar,
          PBW.FormalQuadOp.toWeyl_Q]
    have hP : PBW.evalFormalAtOneK K (PBW.dc2CounterexampleEndFormal K PBW.WeylA2Param.P) =
        PBW.dc2CounterexampleEnd K (PBW.evalFormalAtOneK K PBW.WeylA2Param.P) := by
      have h0 : PBW.evalFormalAtOneK K (PBW.WeylA2Param.P : PBW.WeylA2Formal K) = PBW.WeylA2Param.P := by
        simp [PBW.evalFormalAtOneK, PBW.WeylA2Param.P]
      rw [h0, PBW.dc2CounterexampleEndFormal, PBW.WeylA2Param.liftWeylA2Param_P,
          PBW.dc2CounterexampleEnd, PBW.WeylA2Param.liftWeylA2Param_P,
          PBW.PhatFormal, PBW.evalFormalAtOneK_ratCast, PBW.Phat, PBW.Phat_Q, PBW.Phat_hbar,
          PBW.FormalQuadOp.toWeyl_Q]
    have hZ : PBW.evalFormalAtOneK K (PBW.dc2CounterexampleEndFormal K PBW.WeylA2Param.Z) =
        PBW.dc2CounterexampleEnd K (PBW.evalFormalAtOneK K PBW.WeylA2Param.Z) := by
      have h0 : PBW.evalFormalAtOneK K (PBW.WeylA2Param.Z : PBW.WeylA2Formal K) = PBW.WeylA2Param.Z := by
        simp [PBW.evalFormalAtOneK, PBW.WeylA2Param.Z]
      rw [h0, PBW.dc2CounterexampleEndFormal, PBW.WeylA2Param.liftWeylA2Param_Z,
          PBW.dc2CounterexampleEnd, PBW.WeylA2Param.liftWeylA2Param_Z,
          PBW.ZhatFormal, PBW.evalFormalAtOneK_ratCast, PBW.Zhat, PBW.Zhat_Q, PBW.Zhat_hbar,
          PBW.FormalQuadOp.toWeyl_Q]
    rw [PBW.WeylA2Param.eq_sum_single B]
    unfold Finsupp.sum
    simp only [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PBW.WeylA2Param.single_eq_gen_prod]
    have hscal : ∀ p : Polynomial K,
        PBW.evalFormalAtOneK K (PBW.dc2CounterexampleEndFormal K (algebraMap (Polynomial K) _ p)) =
        PBW.dc2CounterexampleEnd K (PBW.evalFormalAtOneK K (algebraMap (Polynomial K) _ p)) := fun p => by
      rw [AlgHom.commutes]
      have h1 : PBW.evalFormalAtOneK K (algebraMap (Polynomial K) (PBW.WeylA2Formal K) p) =
          algebraMap K (PBW.WeylA2 K) (p.eval 1) := by
        change PBW.WeylA2Param.mapBaseHom (Polynomial.evalRingHom (1 : K)) _
          (PBW.WeylA2Param.single PBW.PolyMonom4.one p) =
          PBW.WeylA2Param.single PBW.PolyMonom4.one (p.eval 1)
        rw [PBW.WeylA2Param.mapBaseHom_single]
        rfl
      rw [h1, AlgHom.commutes]
    simp only [map_mul, map_pow, hscal, hX, hQ, hP, hZ]
  exact hcomm (toPBW (Polynomial K) Polynomial.X A)

theorem dc2EndFormal_not_surjective (K : Type u) [Field K] [CharZero K] :
    ¬ Function.Surjective (dc2EndFormal K) := by
  intro hsurj
  rcases hsurj WeylA2Param.X with ⟨A, hA⟩
  have h1 := congrArg (evalFormalAtOne K) hA
  rw [dc2EndFormal_eval_one] at h1
  have hX1 : evalFormalAtOne K (WeylA2Param.X : WeylA2Formal K) = WeylA2Param.X := by
    simp [evalFormalAtOne, WeylA2Param.X]
  rw [hX1] at h1
  exact (dc2End_not_surjective K).1 (evalFormalAtOne K A) h1

private lemma support_mapDomain_polyMonom {K : Type u} [CommRing K] (A : PBW.WeylA2 K) :
    let c : PolyMonom4 →₀ K := A.toFinsupp.mapDomain polyMonomEquiv.symm
    pbwEval c = fromPBW K 1 A ∧
    c.support.card = A.toFinsupp.support.card ∧
    c.support.sup PolyMonom4.momDeg = A.toFinsupp.support.sup PBW.PolyMonom4.momDeg ∧
    c.support.sup PolyMonom4.totalDeg = A.toFinsupp.support.sup PBW.PolyMonom4.totalDeg := by
  dsimp only
  set c : PolyMonom4 →₀ K := A.toFinsupp.mapDomain polyMonomEquiv.symm
  have heval : pbwEval c = fromPBW K 1 A := by
    apply (weylA2ParamEquiv K 1).injective
    change toPBW K 1 (pbwEval c) = toPBW K 1 (fromPBW K 1 A)
    rw [toPBW_pbwEval, toPBW_fromPBW]
    apply PBW.WeylA2Param.ext
    intro m
    change (c.mapDomain polyMonomEquiv) m = A.toFinsupp m
    rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
    simp
  have hsupp : c.support = A.toFinsupp.support.image polyMonomEquiv.symm := by
    ext m
    simp only [Finsupp.mem_support_iff, Finset.mem_image, c, Finsupp.mapDomain_equiv_apply]
    constructor
    · intro hm
      exact ⟨polyMonomEquiv m, by simpa using hm, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
  have hcard : c.support.card = A.toFinsupp.support.card := by
    rw [hsupp, Finset.card_image_of_injective _ polyMonomEquiv.symm.injective]
  have hmom : c.support.sup PolyMonom4.momDeg = A.toFinsupp.support.sup PBW.PolyMonom4.momDeg := by
    rw [hsupp, Finset.sup_image]
    rfl
  have htot : c.support.sup PolyMonom4.totalDeg = A.toFinsupp.support.sup PBW.PolyMonom4.totalDeg := by
    rw [hsupp, Finset.sup_image]
    rfl
  exact ⟨heval, hcard, hmom, htot⟩

theorem dc2End_pbw_certificates (K : Type u) [Field K] [CharZero K] :
    ∃ cX cQ cP cZ : PolyMonom4 →₀ K,
      pbwEval cX = dc2End K WeylA2Param.X ∧
      pbwEval cQ = dc2End K WeylA2Param.Q ∧
      pbwEval cP = dc2End K WeylA2Param.P ∧
      pbwEval cZ = dc2End K WeylA2Param.Z ∧
      cX.support.card = 324 ∧ cQ.support.card = 463 ∧
      cP.support.card = 707 ∧ cZ.support.card = 538 ∧
      cX.support.sup PolyMonom4.momDeg = 2 ∧ cQ.support.sup PolyMonom4.momDeg = 2 ∧
      cP.support.sup PolyMonom4.momDeg = 2 ∧ cZ.support.sup PolyMonom4.momDeg = 2 ∧
      cX.support.sup PolyMonom4.totalDeg = 27 ∧ cQ.support.sup PolyMonom4.totalDeg = 29 ∧
      cP.support.sup PolyMonom4.totalDeg = 32 ∧ cZ.support.sup PolyMonom4.totalDeg = 30 := by
  have hX := support_mapDomain_polyMonom (PBW.dc2CounterexampleEnd K PBW.WeylA2Param.X)
  have hQ := support_mapDomain_polyMonom (PBW.dc2CounterexampleEnd K PBW.WeylA2Param.Q)
  have hP := support_mapDomain_polyMonom (PBW.dc2CounterexampleEnd K PBW.WeylA2Param.P)
  have hZ := support_mapDomain_polyMonom (PBW.dc2CounterexampleEnd K PBW.WeylA2Param.Z)
  have hcards := PBW.dc2CounterexampleEnd_termCounts K
  have hmoms := PBW.dc2CounterexampleEnd_momentumDegrees K
  have htots := PBW.dc2CounterexampleEnd_totalDegrees K
  refine ⟨(PBW.dc2CounterexampleEnd K PBW.WeylA2Param.X).toFinsupp.mapDomain polyMonomEquiv.symm,
          (PBW.dc2CounterexampleEnd K PBW.WeylA2Param.Q).toFinsupp.mapDomain polyMonomEquiv.symm,
          (PBW.dc2CounterexampleEnd K PBW.WeylA2Param.P).toFinsupp.mapDomain polyMonomEquiv.symm,
          (PBW.dc2CounterexampleEnd K PBW.WeylA2Param.Z).toFinsupp.mapDomain polyMonomEquiv.symm,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [dc2End] using hX.1
  · simpa [dc2End] using hQ.1
  · simpa [dc2End] using hP.1
  · simpa [dc2End] using hZ.1
  · rw [hX.2.1]; exact hcards.1
  · rw [hQ.2.1]; exact hcards.2.1
  · rw [hP.2.1]; exact hcards.2.2.1
  · rw [hZ.2.1]; exact hcards.2.2.2.1
  · rw [hX.2.2.1]; exact hmoms.1
  · rw [hQ.2.2.1]; exact hmoms.2.1
  · rw [hP.2.2.1]; exact hmoms.2.2.1
  · rw [hZ.2.2.1]; exact hmoms.2.2.2
  · rw [hX.2.2.2]; exact htots.1
  · rw [hQ.2.2.2]; exact htots.2.1
  · rw [hP.2.2.2]; exact htots.2.2.1
  · rw [hZ.2.2.2]; exact htots.2.2.2

private lemma pbw_momDegLe_mvXQToWeyl {K : Type u} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    PBW.momDegLe 0 (PBW.mvXQToWeyl P) := by
  intro m hm
  have hmem : ∃ e ∈ P.support, m ∈ (PBW.WeylA2Param.single (ħ := (1 : K)) ⟨e 0, e 1, 0, 0⟩ (P.coeff e)).toFinsupp.support := by
    by_contra hall
    push Not at hall
    have hz : (PBW.mvXQToWeyl P).toFinsupp m = 0 := by
      change (∑ e ∈ P.support, PBW.WeylA2Param.single (ħ := (1 : K)) ⟨e 0, e 1, 0, 0⟩ (P.coeff e)).toFinsupp m = 0
      rw [PBW.WeylA2Param.toFinsupp_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun e he => Finsupp.notMem_support_iff.mp (hall e he)
    exact Finsupp.mem_support_iff.mp hm hz
  rcases hmem with ⟨e, _, hme⟩
  rw [PBW.WeylA2Param.toFinsupp_single, Finsupp.mem_support_iff] at hme
  have hmeq : m = ⟨e 0, e 1, 0, 0⟩ := by
    by_contra hne
    exact hme (Finsupp.single_eq_of_ne hne)
  rw [hmeq]; rfl

private lemma pbw_momDegLe_add {K : Type u} [CommRing K] {d : ℕ} {A B : PBW.WeylA2 K}
    (hA : PBW.momDegLe d A) (hB : PBW.momDegLe d B) : PBW.momDegLe d (A + B) := by
  intro m hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
  · exact hA m h1
  · exact hB m h2

private lemma pbw_momDegLe_mul_P {K : Type u} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    PBW.momDegLe 1 (PBW.mvXQToWeyl P * PBW.WeylA2Param.P) := by
  intro m hm
  change m ∈ ((∑ e ∈ P.support, PBW.WeylA2Param.single (ħ := (1 : K)) ⟨e 0, e 1, 0, 0⟩ (P.coeff e)) *
    PBW.WeylA2Param.P).toFinsupp.support at hm
  rw [Finset.sum_mul] at hm
  have hmem : ∃ e ∈ P.support, m ∈ (PBW.WeylA2Param.single (ħ := (1 : K)) ⟨e 0, e 1, 0, 0⟩ (P.coeff e) *
      PBW.WeylA2Param.P).toFinsupp.support := by
    by_contra hall
    push Not at hall
    have hz : (∑ e ∈ P.support, PBW.WeylA2Param.single (ħ := (1 : K)) ⟨e 0, e 1, 0, 0⟩ (P.coeff e) *
        PBW.WeylA2Param.P).toFinsupp m = 0 := by
      rw [PBW.WeylA2Param.toFinsupp_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun e he => Finsupp.notMem_support_iff.mp (hall e he)
    exact Finsupp.mem_support_iff.mp hm hz
  rcases hmem with ⟨e, _, hme⟩
  have hmul : PBW.WeylA2Param.single (ħ := (1 : K)) ⟨e 0, e 1, 0, 0⟩ (P.coeff e) * PBW.WeylA2Param.P =
      PBW.WeylA2Param.single ⟨e 0, e 1, 1, 0⟩ (P.coeff e) := by
    rw [PBW.WeylA2Param.single_eq_gen_prod, PBW.WeylA2Param.single_eq_gen_prod]
    simp [mul_assoc]
  rw [hmul, PBW.WeylA2Param.toFinsupp_single, Finsupp.mem_support_iff] at hme
  have hmeq : m = ⟨e 0, e 1, 1, 0⟩ := by
    by_contra hne
    exact hme (Finsupp.single_eq_of_ne hne)
  rw [hmeq]; simp [PBW.PolyMonom4.momDeg]

private lemma pbw_momDegLe_mul_Z {K : Type u} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    PBW.momDegLe 1 (PBW.mvXQToWeyl P * PBW.WeylA2Param.Z) := by
  intro m hm
  change m ∈ ((∑ e ∈ P.support, PBW.WeylA2Param.single (ħ := (1 : K)) ⟨e 0, e 1, 0, 0⟩ (P.coeff e)) *
    PBW.WeylA2Param.Z).toFinsupp.support at hm
  rw [Finset.sum_mul] at hm
  have hmem : ∃ e ∈ P.support, m ∈ (PBW.WeylA2Param.single (ħ := (1 : K)) ⟨e 0, e 1, 0, 0⟩ (P.coeff e) *
      PBW.WeylA2Param.Z).toFinsupp.support := by
    by_contra hall
    push Not at hall
    have hz : (∑ e ∈ P.support, PBW.WeylA2Param.single (ħ := (1 : K)) ⟨e 0, e 1, 0, 0⟩ (P.coeff e) *
        PBW.WeylA2Param.Z).toFinsupp m = 0 := by
      rw [PBW.WeylA2Param.toFinsupp_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun e he => Finsupp.notMem_support_iff.mp (hall e he)
    exact Finsupp.mem_support_iff.mp hm hz
  rcases hmem with ⟨e, _, hme⟩
  have hmul : PBW.WeylA2Param.single (ħ := (1 : K)) ⟨e 0, e 1, 0, 0⟩ (P.coeff e) * PBW.WeylA2Param.Z =
      PBW.WeylA2Param.single ⟨e 0, e 1, 0, 1⟩ (P.coeff e) := by
    rw [PBW.WeylA2Param.single_eq_gen_prod, PBW.WeylA2Param.single_eq_gen_prod]
    simp [mul_assoc]
  rw [hmul, PBW.WeylA2Param.toFinsupp_single, Finsupp.mem_support_iff] at hme
  have hmeq : m = ⟨e 0, e 1, 0, 1⟩ := by
    by_contra hne
    exact hme (Finsupp.single_eq_of_ne hne)
  rw [hmeq]; simp [PBW.PolyMonom4.momDeg]

private lemma pbw_slotPolyXQ_add {K : Type u} [CommRing K] (c d : ℕ) (A B : PBW.WeylA2 K) :
    PBW.slotPolyXQ c d (A + B) = PBW.slotPolyXQ c d A + PBW.slotPolyXQ c d B := by
  unfold PBW.slotPolyXQ
  rw [PBW.WeylA2Param.toFinsupp_add]
  refine Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp) (fun m a b => ?_)
  split_ifs <;> simp [map_add]

private lemma pbw_slotPolyXQ_sum {K : Type u} [CommRing K] {ι : Type*} (c d : ℕ)
    (s : Finset ι) (f : ι → PBW.WeylA2 K) :
    PBW.slotPolyXQ c d (∑ i ∈ s, f i) = ∑ i ∈ s, PBW.slotPolyXQ c d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PBW.slotPolyXQ]
  | insert a s ha ih => simp [Finset.sum_insert ha, pbw_slotPolyXQ_add, ih]

private lemma pbw_slotPolyXQ_mvXQToWeyl {K : Type u} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    PBW.slotPolyXQ 0 0 (PBW.mvXQToWeyl P) = P := by
  conv_rhs => rw [MvPolynomial.as_sum P]
  change PBW.slotPolyXQ 0 0 (∑ m ∈ P.support,
    PBW.WeylA2Param.single (ħ := (1 : K)) ⟨m 0, m 1, 0, 0⟩ (P.coeff m)) = _
  rw [pbw_slotPolyXQ_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold PBW.slotPolyXQ
  rw [PBW.WeylA2Param.toFinsupp_single, Finsupp.sum_single_index (by simp)]
  simp only [and_self, ↓reduceIte]
  have hm : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) = m := by
    ext i; fin_cases i <;> simp
  rw [hm]

theorem linear_momentum_jc2 {K : Type u} [Field K] [CharZero K]
    (φ : WeylA2 K →ₐ[K] WeylA2 K)
    (f g aP bP cP aZ bZ cZ : MvPolynomial (Fin 2) K)
    (hX : φ WeylA2Param.X = mvXQToWeyl f)
    (hQ : φ WeylA2Param.Q = mvXQToWeyl g)
    (hP : φ WeylA2Param.P =
      mvXQToWeyl aP * WeylA2Param.P + mvXQToWeyl bP * WeylA2Param.Z + mvXQToWeyl cP)
    (hZ : φ WeylA2Param.Z =
      mvXQToWeyl aZ * WeylA2Param.P + mvXQToWeyl bZ * WeylA2Param.Z + mvXQToWeyl cZ) :
    IsUnit (mvDeriv2 0 f * mvDeriv2 1 g - mvDeriv2 1 f * mvDeriv2 0 g) := by
  let ψ : PBW.WeylA2 K →ₐ[K] PBW.WeylA2 K := ((toPBW K 1).comp φ).comp (fromPBW K 1)
  have hψX : ψ PBW.WeylA2Param.X = PBW.mvXQToWeyl f := by
    simp [ψ, hX, toPBW_mvXQToWeyl]
  have hψQ : ψ PBW.WeylA2Param.Q = PBW.mvXQToWeyl g := by
    simp [ψ, hQ, toPBW_mvXQToWeyl]
  have hψP : ψ PBW.WeylA2Param.P =
      PBW.mvXQToWeyl aP * PBW.WeylA2Param.P + PBW.mvXQToWeyl bP * PBW.WeylA2Param.Z +
      PBW.mvXQToWeyl cP := by
    simp [ψ, hP, toPBW_mvXQToWeyl]
  have hψZ : ψ PBW.WeylA2Param.Z =
      PBW.mvXQToWeyl aZ * PBW.WeylA2Param.P + PBW.mvXQToWeyl bZ * PBW.WeylA2Param.Z +
      PBW.mvXQToWeyl cZ := by
    simp [ψ, hZ, toPBW_mvXQToWeyl]
  have hres := PBW.linear_momentum_reduces_to_JC2 ψ
    (by rw [hψX]; exact pbw_momDegLe_mvXQToWeyl f)
    (by rw [hψQ]; exact pbw_momDegLe_mvXQToWeyl g)
    (by
      rw [hψP]
      exact pbw_momDegLe_add
        (pbw_momDegLe_add (pbw_momDegLe_mul_P aP) (pbw_momDegLe_mul_Z bP))
        (fun m hm => Nat.le_trans (pbw_momDegLe_mvXQToWeyl cP m hm) (Nat.zero_le 1)))
    (by
      rw [hψZ]
      exact pbw_momDegLe_add
        (pbw_momDegLe_add (pbw_momDegLe_mul_P aZ) (pbw_momDegLe_mul_Z bZ))
        (fun m hm => Nat.le_trans (pbw_momDegLe_mvXQToWeyl cZ m hm) (Nat.zero_le 1)))
  dsimp only at hres
  rw [hψX, hψQ, pbw_slotPolyXQ_mvXQToWeyl, pbw_slotPolyXQ_mvXQToWeyl] at hres
  exact hres

end DC2Minimal.Bridge
