module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Sector

/-! Identify the closure of the represented future records with the physical heat-generated sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total

open Critical Filter MeasureTheory QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero measurable_move)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open Reheat.Axis.Surface.Lift (Cut Steps Wick Positive act observe observeNeg)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.Probe (Traces Clock)
open Reheat.Axis.Surface.Lift (positive_cons heat_add observe_move)
open Recovery.Plane (vacuum vacuum_ae)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H} {Ω : H}
    {hS : IsRawField S} {hQ : Q ∈ family S} {T : Traces hm}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] H}

open Recovery.Plane (futureSpace)
open Recovery.Strong.Magnetic (info info_le)
open Selection.Letter.Packet.Field.Plane (zeroRecord normal thickness)
open Selection.Letter.Packet.Field.Annulus (move_info)
open NonGaussian.Charge.Truncation (continuous_clip)
open Surface.Lift (cyclic seeds mem_cyclic)

theorem observe_future (T : Traces hm) {l : Steps} (hl : Surface.Lift.Positive l)
    {s : ℝ} (hs : 0 ≤ s) : Measurable[info Recovery.Plane.future] (observe T l s) := by
  induction l generalizing s with
  | nil => exact measurable_const
  | cons z l ih =>
    obtain ⟨t,k⟩ := z
    obtain ⟨ht,hl⟩ := positive_cons.mp hl
    have hu := add_pos_of_nonneg_of_pos hs ht
    have hlim : Tendsto thickness atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hu).exists
    let W := Selection.Letter.Packet.Field.Plane.Projection.strip normal 0 (thickness n)
    have hW : zeroRecord ≤ info W := iInf_le _ n
    let a := k.letter
    have hread : Measurable[info Recovery.Plane.future]
        ((T.read a.color a.level a.point.2) ∘ move (Pi.single 0 (s+t))) := by
      refine ((T.measurable _ _ _).mono hW le_rfl).comp
        (move_info (Pi.single 0 (s+t)) fun y hy => ?_)
      have hy' := hy.1
      change 0 - thickness n < (y - (Pi.single 0 (s+t) : Point 2)) 0 at hy'
      rw [Pi.sub_apply,Pi.single_eq_same] at hy'
      change 0 < y 0
      linarith only [hy',hn]
    exact ((continuous_clip k.c).measurable.comp hread).mul (ih hl hu.le)

theorem word_future (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm)
    {l : Steps} (hl : Surface.Lift.Positive l) : word hS hQ T l ∈ futureSpace Q := by
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ?_
  exact (Complex.continuous_ofReal.measurable.comp
    (observe_future T hl (le_refl 0))).aestronglyMeasurable.congr (word_ae hS hQ T l).symm

theorem domain (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm) :
    future hS hQ T = futureSpace Q := by
  refine le_antisymm ?_ (contains_future hS hQ T)
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_aestronglyMeasurable (F := ℂ) (p := 2) (μ := Q.toMeasure) (info_le _))
  rintro _ ⟨i,rfl⟩
  exact word_future hS hQ T i.property

variable (r : Represents hS hQ T C Ω B J)

include r

theorem image {x : Lp ℂ 2 Q.toMeasure} (hx : x ∈ futureSpace Q) : J x ∈ cyclic C Ω B := by
  have he : future hS hQ T ≤ (cyclic C Ω B).comap J.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage J.continuous)
    rintro _ ⟨i,rfl⟩
    change J (word hS hQ T i.val) ∈ cyclic C Ω B
    rw [r.exact_word i.property]
    exact mem_cyclic i.property
  exact he (contains_future hS hQ T hx)

/-- The entire physical magnetic sector is the closure of the positive-time records. -/
theorem range_eq :
    closure (J '' (futureSpace Q : Set (Lp ℂ 2 Q.toMeasure))) = (cyclic C Ω B : Set H) := by
  refine Set.Subset.antisymm (closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact image r hx
  · change cyclic C Ω B ≤ ((futureSpace Q).map J.toLinearMap).topologicalClosure
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨l,hl,rfl⟩
    exact ⟨_,word_future hS hQ T hl,r.exact_word hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total
end
