module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Operator

/-! Strong continuity of the transformations suffices to move
a conditional expectation, even when the observed sets are
unbounded and may approach the limiting set from either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Projection

open MeasureTheory Filter Recovery.Separation.Boundary
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {U V : MeasurableSpace Ω}
    [M : MeasurableSpace Ω] {μ : Measure Ω}

theorem moving (hu : U ≤ M) {D : ℕ → MeasurableSpace Ω} (hd : ∀ n, D n ≤ M)
    {f g : ℕ → Ω → Ω} (hf : ∀ n, MeasurePreserving (f n) μ μ)
    (hg : ∀ n, MeasurePreserving (g n) μ μ)
    (he : ∀ n, Function.LeftInverse (g n) (f n))
    (ha : ∀ n, @Measurable Ω Ω (D n) U (f n))
    (hb : ∀ n, @Measurable Ω Ω U (D n) (g n))
    (ht : ∀ x : Space μ, Tendsto (fun n => pull (hf n) x) atTop (𝓝 x))
    (x : Space μ) :
    Tendsto (fun n => operator μ (hd n) x) atTop (𝓝 (operator μ hu x)) := by
  refine (ht _).congr_dist ?_
  have hz := tendsto_iff_dist_tendsto_zero.mp (ht x)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz
  rw [← commute hu (hd n) (hf n) (hg n) (he n) (ha n) (hb n),
    dist_eq_norm,dist_eq_norm,← map_sub]
  exact bound _ _

theorem prediction [IsFiniteMeasure μ] (hu : U ≤ M)
    {D : ℕ → MeasurableSpace Ω} (hd : ∀ n, D n ≤ M)
    (ht : ∀ x : Space μ,
      Tendsto (fun n => operator μ (hd n) x) atTop (𝓝 (operator μ hu x))) :
    ProjectionLimit μ D U := by
  intro X hX
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp (ht (hX.toLp X))).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  refine h.congr fun n => ?_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (operator μ (hd n) (hX.toLp X)) (operator μ hu (hX.toLp X)),
    hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) (hd n),
    hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) hu] with ω h₁ h₂ h₃
  rw [Real.inner_apply,h₁,Pi.sub_apply,sq]
  exact congrArg (fun z => z*z) (congrArg₂ (· - ·) h₂ h₃)

theorem transport [IsFiniteMeasure μ] (hu : U ≤ M)
    {D : ℕ → MeasurableSpace Ω} (hd : ∀ n, D n ≤ M)
    {f g : ℕ → Ω → Ω} (hf : ∀ n, MeasurePreserving (f n) μ μ)
    (hg : ∀ n, MeasurePreserving (g n) μ μ)
    (he : ∀ n, Function.LeftInverse (g n) (f n))
    (ha : ∀ n, @Measurable Ω Ω (D n) U (f n))
    (hb : ∀ n, @Measurable Ω Ω U (D n) (g n))
    (ht : ∀ x : Space μ, Tendsto (fun n => pull (hf n) x) atTop (𝓝 x)) :
    ProjectionLimit μ D U :=
  prediction hu hd (moving hu hd hf hg he ha hb ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Projection
end
