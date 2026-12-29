module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates.Algebra
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cyclic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut

/-! The one-sided records determine the action of every joint event on the magnetic image. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory
open Critical
open Planar.Recovery.Plane (space vacuum)
open Planar.Recovery.Plane.Arm.Product (Chart Code cut cut_ae cut_adjoint cut_mul multiplier)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : FieldLaw 2} {j : space μ →ₗᵢ[ℂ] H} {S : Set (Field 2)} {X : H →L[ℂ] H}

/-- The adjoint embedding carries a self-adjoint restriction to the field event. -/
private theorem adjoint_restrict (hs : IsSelfAdjoint X) (hr : Restricts j S X) (v : H) :
    ⇑(j.toContinuousLinearMap.adjoint (X v)).val =ᵐ[μ.toMeasure]
      S.indicator ⇑(j.toContinuousLinearMap.adjoint v).val := by
  let w := j.toContinuousLinearMap.adjoint v
  obtain ⟨y,_,hy⟩ := hr w
  suffices he : j.toContinuousLinearMap.adjoint (X v) = y by rwa [he]
  apply ext_inner_left ℂ
  intro x
  obtain ⟨x',hx,hx'⟩ := hr x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪j x,X v⟫_ℂ = ⟪x,y⟫_ℂ
  calc
    _ = ⟪X (j x),v⟫_ℂ := by
      conv_rhs => rw [← hs.star_eq,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪x',w⟫_ℂ := by
      rw [hx]
      exact (ContinuousLinearMap.adjoint_inner_right j.toContinuousLinearMap x' v).symm
    _ = ⟪x,y⟫_ℂ := by
      change ⟪x'.val,w.val⟫_ℂ = ⟪x.val,y.val⟫_ℂ
      rw [L2.inner_def,L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hy,hx'] with φ h₁ h₂
      rw [h₁,h₂]
      by_cases h : φ ∈ S <;> simp [h]

/-- Conversely the adjoint identity makes a projection a restriction. -/
private theorem restrict_adjoint (hs : IsSelfAdjoint X) (hp : X * X = X)
    (hr : ∀ v, ⇑(j.toContinuousLinearMap.adjoint (X v)).val =ᵐ[μ.toMeasure]
      S.indicator ⇑(j.toContinuousLinearMap.adjoint v).val) : Restricts j S X := by
  intro y
  let w := j.toContinuousLinearMap.adjoint (X (j y))
  have hj : j.toContinuousLinearMap.adjoint (j y) = y :=
    congrArg (fun T : space μ →L[ℂ] space μ => T y) j.adjoint_comp_self
  have hw : ⇑w.val =ᵐ[μ.toMeasure] S.indicator ⇑y.val := by
    have h := hr (j y)
    rwa [hj] at h
  refine ⟨w,?_,hw⟩
  have hv : ⟪X (j y),X (j y)⟫_ℂ = ⟪w,w⟫_ℂ := by
    calc
      _ = ⟪j y,X (j y)⟫_ℂ := by
        conv_lhs => rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
          hs.star_eq,← mul_apply_eq_comp,hp]
      _ = ⟪y,w⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right j.toContinuousLinearMap y _).symm
      _ = ⟪w,w⟫_ℂ := by
        change ⟪y.val,w.val⟫_ℂ = ⟪w.val,w.val⟫_ℂ
        rw [L2.inner_def,L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hw] with φ h
        rw [h]
        by_cases hφ : φ ∈ S <;> simp [hφ]
  have hcross : ⟪X (j y),j w⟫_ℂ = ⟪w,w⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left j.toContinuousLinearMap w _).symm
  have hcross' : ⟪j w,X (j y)⟫_ℂ = ⟪w,w⟫_ℂ := by
    rw [← inner_conj_symm,hcross,← hv,inner_conj_symm]
  have hz : ⟪X (j y) - j w,X (j y) - j w⟫_ℂ = 0 := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hv,hcross,hcross',j.inner_map_map]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

variable {ι : Type*} [Fintype ι] {h : ι → Set ℂ} {q : Chart ι Code Code} {Ω : H}
    {e : Planar.Recovery.Plane.Arm.Product.Coordinates q Ω j}
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}

/-- The common record and all the side records read together. -/
@[expose] def Record.read (R : Record h e) (φ : Field 2) : Code × (ι → Code) :=
  (R.c φ,fun i => R.x i φ)

theorem Record.measurable_read (R : Record h e) : Measurable R.read :=
  (R.measurable_c.mono (Planar.Recovery.Plane.Footprint.J_le μ _) le_rfl).prodMk
    (measurable_pi_iff.mpr fun i =>
      (R.measurable_x i).mono (Planar.Recovery.Plane.Footprint.J_le μ _) le_rfl)

theorem cut_mem (he : e.In D) (T : Set (Code × (ι → Code))) (hT : MeasurableSet T) :
    e.U.conjStarAlgEquiv (cut q.law T hT) ∈ D :=
  he _ _ _

private theorem conj_projection (T : Set (Code × (ι → Code))) (hT : MeasurableSet T) :
    IsSelfAdjoint (e.U.conjStarAlgEquiv (cut q.law T hT)) ∧
      e.U.conjStarAlgEquiv (cut q.law T hT) * e.U.conjStarAlgEquiv (cut q.law T hT) =
        e.U.conjStarAlgEquiv (cut q.law T hT) := by
  constructor
  · rw [IsSelfAdjoint,← map_star,ContinuousLinearMap.star_eq_adjoint,cut_adjoint]
  · rw [← map_mul,cut_mul]
    congr 1
    simp only [inter_self]

/-- Every joint event of the chart restricts magnetic vectors to the
corresponding event of the field records. -/
theorem Record.restricts [Nonempty ι] (R : Record h e) (s : Sector Ω M D j) (he : e.In D)
    (T : Set (Code × (ι → Code))) (hT : MeasurableSet T) :
    Restricts j (R.read ⁻¹' T) (e.U.conjStarAlgEquiv (cut q.law T hT)) := by
  let L : q.space →L[ℂ] Lp ℂ 2 μ.toMeasure :=
    (Planar.Recovery.Plane.planeSpace μ).subtypeL.comp
      (j.toContinuousLinearMap.adjoint.comp e.U.toLinearIsometry.toContinuousLinearMap)
  have hcut (Q : Set (Code × (ι → Code))) (hQ : MeasurableSet Q) (f : q.space) :
      L (cut q.law Q hQ f) =
        (j.toContinuousLinearMap.adjoint (e.U.conjStarAlgEquiv (cut q.law Q hQ) (e.U f))).val := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,e.U.symm_apply_apply]
    rfl
  have hall := q.intertwine_all μ.toMeasure R.read R.measurable_read L (fun i Q hQ => by
    apply ContinuousLinearMap.ext
    intro f
    change L (q.side i Q hQ f) = cut μ.toMeasure _ _ (L f)
    apply Lp.ext
    have hm : e.U.conjStarAlgEquiv (q.side i Q hQ) ∈ D := cut_mem he _ _
    have hr := s.restrict hm (R.marks i Q hQ)
    have ha := adjoint_restrict (conj_projection _ _).1 hr (e.U f)
    rw [Chart.side,hcut]
    refine ha.trans ?_
    filter_upwards [cut_ae μ.toMeasure _ (((measurable_fst.prodMk ((measurable_pi_apply i).comp
      measurable_snd)).comp R.measurable_read) hQ) (L f)] with φ hφ
    exact hφ.symm) T hT
  refine restrict_adjoint (conj_projection T hT).1 (conj_projection T hT).2 fun v => ?_
  have hv := DFunLike.congr_fun hall (e.U.symm v)
  change L (cut q.law T hT (e.U.symm v)) = cut μ.toMeasure _ _ (L (e.U.symm v)) at hv
  rw [hcut,e.U.apply_symm_apply] at hv
  rw [hv]
  filter_upwards [cut_ae μ.toMeasure (R.read ⁻¹' T) (R.measurable_read hT) (L (e.U.symm v))] with φ hφ
  rw [hφ]
  have hL : L (e.U.symm v) = (j.toContinuousLinearMap.adjoint v).val := by
    change (j.toContinuousLinearMap.adjoint (e.U (e.U.symm v))).val = _
    rw [e.U.apply_symm_apply]
  rw [hL]

/-- A joint event with zero field probability has a zero cut when the cut
commutes with one nonempty local algebra. -/
theorem Record.null [Nonempty ι] (R : Record h e) (s : Sector Ω M D j) (he : e.In D)
    (T : Set (Code × (ι → Code))) (hT : MeasurableSet T) {C : Set ℂ} (hC : IsOpen C) (hne : C.Nonempty)
    (hm : e.U.conjStarAlgEquiv (cut q.law T hT) ∈ (M C).commutant)
    (hz : μ.toMeasure (R.read ⁻¹' T) = 0) : q.law T = 0 := by
  rw [← Planar.Recovery.Plane.Arm.Product.cut_null q.law T hT]
  apply e.U.conjStarAlgEquiv.injective
  rw [map_zero]
  have h₁ := (R.restricts s he T hT).marks s.vacuum
  have h₂ : Marks j (∅ : Set (Field 2)) ((0 : H →L[ℂ] H) Ω) :=
    ⟨0,by
      filter_upwards [Lp.coeFn_zero ℂ 2 μ.toMeasure] with φ hφ
      change (0 : Lp ℂ 2 μ.toMeasure) φ = _
      rw [hφ]
      simp,by rw [map_zero]; rfl⟩
  exact s.unique hC hne hm (zero_mem _) (ae_eq_empty.mpr hz) h₁ h₂

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
