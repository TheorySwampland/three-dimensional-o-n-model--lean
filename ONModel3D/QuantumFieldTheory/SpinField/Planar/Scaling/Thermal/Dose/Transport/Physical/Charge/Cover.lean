module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Atom.Exist
import Mathlib.Tactic.Linarith

/-! The indecomposable parts exhaust the space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (cut)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {X Y : Set ℂ} {K : H →L[ℂ] H}

/-- Every invariant multiplier projection contains an indecomposable part. -/
theorem exists_bottom (B : Board M D P X Y) (hD : D ≤ D.commutant) (hk : ∀ x ∈ P, K x ∈ P) (hs : K.adjoint = K)
    (hc : IsCompactOperator K) (hp : ∀ x, x ≠ 0 → 0 < (⟪x, K x⟫_ℂ).re) {q : H →L[ℂ] H} (hq : q ∈ D) (h₁ : q * q = q)
    (h₂ : q.adjoint = q) (hqK : Commute q K) (hne : q ≠ 0) : ∃ v d e, Bottom D P K v d e ∧ q v = v := by
  obtain ⟨t, ht, he⟩ := B.projection hD hq h₁ h₂
  have hc' : IsCompactOperator (B.flat K) := by
    have h := (hc.comp_clm B.E.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
      B.E.symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine (congrArg IsCompactOperator (funext fun x => ?_)).mp h
    change B.E.symm (K (B.E x)) = B.flat K x
    rw [← B.flat_apply, LinearIsometryEquiv.symm_apply_apply]
  have hp' (x : Lp ℂ 2 B.T.law) (hx : x ≠ 0) : 0 < (⟪x, B.flat K x⟫_ℂ).re := by
    rw [← B.E.inner_map_map, B.flat_apply]
    exact hp _ fun h => hx (B.E.injective (h.trans (map_zero _).symm))
  have hcut : cut B.T.law t ht ≠ 0 := fun h => hne (B.E.conjStarAlgEquiv.symm.injective (by
    change B.flat q = B.E.conjStarAlgEquiv.symm 0
    rw [he, h, map_zero]))
  obtain ⟨v, c, s, ms, c₀, v₀, v₁, v₂, s₁, s₂, s₃, s₄, s₅, s₆⟩ := exists_atom (B.flat_keeps.mpr hk)
    (by rw [B.flat_adjoint, hs]) hc' hp' (ht := ht) (by rw [← he]; exact B.flat_commute.mpr hqK) hcut
  let e := B.E.conjStarAlgEquiv (cut B.T.law s ms)
  have hf : B.flat e = cut B.T.law s ms := B.flat_back _
  have hee (x : Lp ℂ 2 B.T.law) : e (B.E x) = B.E (cut B.T.law s ms x) := by rw [← B.flat_apply, hf]
  have hcc : Real.exp (- -Real.log c) = c := by rw [neg_neg, Real.exp_log c₀]
  refine ⟨B.E v, -Real.log c, e, ⟨B.cuts s ms, ?_, ?_, B.flat_commute.mp (by rw [hf]; exact s₁), (B.cone v).mpr v₀,
    by rw [B.E.norm_map, v₁], ?_, by rw [hee, s₂], fun x => ?_, fun x hx hx₀ => ?_, fun r hr hr₁ hr₂ hrK => ?_⟩, ?_⟩
  · rw [← map_mul, (cut_split (μ := B.T.law) s ms).1]
  · refine B.E.conjStarAlgEquiv.symm.injective ?_
    change B.flat e.adjoint = B.flat e
    rw [← B.flat_adjoint, hf, Planar.Recovery.Plane.Arm.Product.cut_adjoint]
  · rw [hcc, ← B.flat_apply, v₂, map_smul]
  · obtain ⟨y, rfl⟩ := B.E.surjective x
    rw [hcc, hee, ← B.flat_apply, B.E.norm_map, B.E.norm_map]
    exact s₃ y
  · obtain ⟨y, rfl⟩ := B.E.surjective x
    rw [hee] at hx₀ ⊢
    rw [B.E.inner_map_map]
    exact s₄ y ((B.cone y).mp hx) fun h => hx₀ (by rw [h, map_zero])
  · obtain ⟨g, hg, hge⟩ := B.projection hD hr hr₁ hr₂
    have h := s₅ g hg (by rw [← hge]; exact B.flat_commute.mpr hrK)
    rw [← B.flat_apply, hge]
    exact h.imp (congrArg B.E) fun h => by rw [h, map_zero]
  · rw [← B.flat_apply, he, s₆]

/-- A closed subspace kept by a star closed family has a projection in its commutant. -/
private theorem projection_commute {N : Submodule ℂ H} [N.HasOrthogonalProjection] {A : H →L[ℂ] H}
    (h₁ : ∀ x ∈ N, A x ∈ N) (h₂ : ∀ x ∈ N, A.adjoint x ∈ N) : Commute N.starProjection A := by
  refine ContinuousLinearMap.ext fun x => ?_
  change N.starProjection (A x) = A (N.starProjection x)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h₁ _ (N.starProjection_apply_mem x)) fun y hy => ?_
  rw [← map_sub, ← A.adjoint_inner_right]
  exact N.starProjection_inner_eq_zero x _ (h₂ y hy)

/-- A vector that no part sees vanishes. -/
theorem covered (B : Board M D P X Y) (hD : D.commutant = D) (hk : ∀ x ∈ P, K x ∈ P) (hs : K.adjoint = K)
    (hc : IsCompactOperator K) (hp : ∀ x, x ≠ 0 → 0 < (⟪x, K x⟫_ℂ).re) {m : H →L[ℂ] H} (hm : m ∈ D) (hmK : Commute m K)
    {x : H} (hx : m x = 0) (h : ∀ v d e, Bottom D P K v d e → m v = 0 → e x = 0) : x = 0 := by
  let N : Submodule ℂ H := {
    carrier := {y | m y = 0 ∧ ∀ v d e, Bottom D P K v d e → m v = 0 → e y = 0}
    zero_mem' := ⟨map_zero _, fun _ _ _ _ _ => map_zero _⟩
    add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero],
      fun v d e hv hv' => by rw [map_add, ha.2 v d e hv hv', hb.2 v d e hv hv', add_zero]⟩
    smul_mem' := fun c y hy => ⟨by rw [map_smul, hy.1, smul_zero],
      fun v d e hv hv' => by rw [map_smul, hy.2 v d e hv hv', smul_zero]⟩ }
  have hN : IsClosed (N : Set H) := by
    have he : (N : Set H) = {y | m y = 0} ∩ ⋂ v, ⋂ d, ⋂ e, ⋂ (_ : Bottom D P K v d e), ⋂ (_ : m v = 0), {y | e y = 0} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [he]
    exact (isClosed_eq m.continuous continuous_const).inter (isClosed_iInter fun v => isClosed_iInter fun d =>
      isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq e.continuous continuous_const)
  have : CompleteSpace N := hN.completeSpace_coe
  have hab {A A' : H →L[ℂ] H} (hA : A ∈ D) (hA' : A' ∈ D) : Commute A A' :=
    VonNeumannAlgebra.mem_commutant_iff.mp (hD.ge hA') A hA
  have keep {A : H →L[ℂ] H} (h₁ : Commute m A) (h₂ : ∀ v d e, Bottom D P K v d e → Commute e A) :
      ∀ y ∈ N, A y ∈ N := fun y hy =>
    ⟨by rw [show m (A y) = A (m y) from DFunLike.congr_fun h₁.eq y, hy.1, map_zero], fun v d e hv hv' => by
      rw [show e (A y) = A (e y) from DFunLike.congr_fun (h₂ v d e hv).eq y, hy.2 v d e hv hv', map_zero]⟩
  have hPD : N.starProjection ∈ D := by
    rw [← hD]
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA => ?_
    exact (projection_commute (keep (hab hm hA) fun v d e hv => hab hv.mem hA)
      (keep (hab hm (star_mem hA)) fun v d e hv => hab hv.mem (star_mem hA))).symm
  have hPK : Commute N.starProjection K := projection_commute (keep hmK fun v d e hv => hv.commute)
    (by rw [hs]; exact keep hmK fun v d e hv => hv.commute)
  by_contra hx₀
  have hxN : N.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr ⟨hx, h⟩
  obtain ⟨v, d, e, hv, hv'⟩ := exists_bottom B hD.ge hk hs hc hp hPD
    (N.isIdempotentElem_starProjection) (isSelfAdjoint_starProjection N) hPK
    fun h₀ => hx₀ (by rw [← hxN, h₀]; rfl)
  have hvN : v ∈ N := Submodule.starProjection_eq_self_iff.mp hv'
  have h₁ := hvN.2 v d e hv hvN.1
  rw [hv.own] at h₁
  have h₂ := hv.unit
  rw [h₁, norm_zero] at h₂
  exact zero_ne_one h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
