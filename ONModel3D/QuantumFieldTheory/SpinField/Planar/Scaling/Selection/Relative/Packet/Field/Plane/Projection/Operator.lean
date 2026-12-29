module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Limit
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-! Transport the prediction of a real square-integrable test when
the observed region moves by a measure-preserving equivalence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Projection

open MeasureTheory Filter Recovery.Separation.Boundary
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {U V : MeasurableSpace Ω}
    [M : MeasurableSpace Ω] {μ : Measure Ω}

abbrev Space (μ : Measure Ω) := Lp ℝ 2 μ

def operator (μ : Measure Ω) (hu : U ≤ M) : Space μ →L[ℝ] Space μ :=
  (lpMeas ℝ ℝ U 2 μ).subtypeL.comp (condExpL2 ℝ ℝ hu)

theorem bound (hu : U ≤ M) (x : Space μ) : ‖operator μ hu x‖ ≤ ‖x‖ :=
  norm_condExpL2_coe_le (𝕜 := ℝ) hu x

theorem range (hu : U ≤ M) (x : Space μ) : AEStronglyMeasurable[U] (operator μ hu x) μ :=
  mem_lpMeas_iff_aestronglyMeasurable.mp (condExpL2 ℝ ℝ hu x).property

theorem inner (hu : U ≤ M) (x : Space μ) {y : Space μ} (hy : AEStronglyMeasurable[U] y μ) :
    ⟪operator μ hu x,y⟫ = ⟪x,y⟫ :=
  inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hu x y hy

theorem symmetric (hu : U ≤ M) (x y : Space μ) :
    ⟪operator μ hu x,y⟫ = ⟪x,operator μ hu y⟫ :=
  inner_condExpL2_left_eq_right (𝕜 := ℝ) hu

theorem represents [IsFiniteMeasure μ] (hu : U ≤ M) (x : Space μ) :
    ⇑(operator μ hu x) =ᵐ[μ] μ[⇑x|U] := by
  have h := (Lp.memLp x).condExpL2_ae_eq_condExp (𝕜 := ℝ) hu
  rwa [Lp.toLp_coeFn] at h

abbrev pull {f : Ω → Ω} (hf : MeasurePreserving f μ μ) : Space μ →ₗᵢ[ℝ] Space μ :=
  Lp.compMeasurePreservingₗᵢ ℝ f hf

theorem pull_read {f : Ω → Ω} (hf : MeasurePreserving f μ μ)
    (hm : @Measurable Ω Ω V U f) {x : Space μ} (hx : AEStronglyMeasurable[U] x μ) :
    AEStronglyMeasurable[V] (pull hf x) μ := by
  refine ⟨hx.mk x ∘ f,hx.stronglyMeasurable_mk.comp_measurable hm,?_⟩
  exact (Lp.coeFn_compMeasurePreserving x hf).trans (hf.quasiMeasurePreserving.ae_eq_comp hx.ae_eq_mk)

theorem undo {f g : Ω → Ω} (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (he : Function.LeftInverse g f) (x : Space μ) :
    pull hf (pull hg x) = x := by
  apply Lp.ext
  refine ((Lp.coeFn_compMeasurePreserving _ hf).trans
    (hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving x hg))).trans ?_
  exact .of_forall fun ω => congrArg x (he ω)

theorem commute (hu : U ≤ M) (hv : V ≤ M)
    {f g : Ω → Ω} (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (he : Function.LeftInverse g f) (ha : @Measurable Ω Ω V U f)
    (hb : @Measurable Ω Ω U V g) (x : Space μ) :
    operator μ hv (pull hf x) = pull hf (operator μ hu x) := by
  let a := operator μ hv (pull hf x)
  let b := pull hf (operator μ hu x)
  have h : AEStronglyMeasurable[V] (a-b) μ :=
    (range hv _).sub (pull_read hf ha (range hu _)) |>.congr (Lp.coeFn_sub _ _).symm
  have hb' : ⟪b,a-b⟫ = ⟪pull hf x,a-b⟫ := by
    have hh := inner hu x (pull_read hg hb h)
    rw [← (pull hf).inner_map_map,← (pull hf).inner_map_map x,undo hf hg he] at hh
    exact hh
  have hz : ⟪a-b,a-b⟫ = 0 := by
    rw [inner_sub_left,show ⟪a,a-b⟫ = _ from inner hv (pull hf x) h,hb',sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Projection
end
