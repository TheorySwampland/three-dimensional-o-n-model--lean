module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round

/-! The full radial source tends in L² to the two reflected
hemispheres, using the same normalization of the original field. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ}

private theorem reading_mem (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (f : RealTest) :
    MemLp (fun ω => (c • ω) (componentTest 0 f)) 2 μ.toMeasure := by
  have hc : Continuous (fun ω : Field 2 => (c • ω) (componentTest 0 f)) :=
    (continuous_eval_const _).comp (continuous_const_smul _)
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  simp only [sq]
  exact (scale_law μ c).integrable_comp_of_integrable (hu 0 0 f f).2.1

private def evaluation (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (f : RealTest) :
    Lp ℝ 2 μ.toMeasure := (reading_mem hu f).toLp _

private theorem evaluation_ae (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (f : RealTest) :
    ⇑(evaluation hu f) =ᵐ[μ.toMeasure] fun ω => (c • ω) (componentTest 0 f) :=
  (reading_mem hu f).coeFn_toLp

private theorem evaluation_sq (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (f : RealTest) :
    ‖evaluation hu f‖ ^ 2 =
      ∫ x : Point 2 × Point 2, Collision.powerKernel Δ x.1 x.2 * f x.1 * f x.2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hi := hu 0 0 f f
  simp only [ite_true] at hi
  refine Eq.trans ?_ hi.2.2
  have h := hi.2.1.aestronglyMeasurable
  rw [ProbabilityMeasure.toMeasure_map] at h ⊢
  erw [integral_map (scale_law μ c).measurable.aemeasurable h]
  refine integral_congr_ae ?_
  filter_upwards [evaluation_ae hu f] with ω hω
  rw [Real.inner_apply,hω]
  rfl

variable (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)

def wholeLp : Lp ℝ 2 μ.toMeasure :=
  half hu + Lp.compMeasurePreserving zeroMirror hz (half hu)

theorem whole_ae : ⇑(wholeLp hu hz) =ᵐ[μ.toMeasure] whole hu := by
  have he := Lp.coeFn_compMeasurePreserving (half hu) hz
  exact (Lp.coeFn_add (half hu) (Lp.compMeasurePreserving zeroMirror hz (half hu))).trans
    (EventuallyEq.rfl.add he)

def roundSample (n : ℕ) : Lp ℝ 2 μ.toMeasure := evaluation hu (round (3-Δ) n)

theorem roundSample_ae (n : ℕ) :
    ⇑(roundSample hu n) =ᵐ[μ.toMeasure] fun ω => (c • ω) (componentTest 0 (round (3-Δ) n)) :=
  evaluation_ae hu _

private theorem sample_residual (n : ℕ) :
    roundSample hu n -
      (sample hu n + Lp.compMeasurePreserving zeroMirror hz (sample hu n)) =
      evaluation hu (residual (3-Δ) n) := by
  let R := Lp.compMeasurePreserving zeroMirror hz (sample hu n)
  have hm : ⇑R =ᵐ[μ.toMeasure] (read c Δ n) ∘ zeroMirror :=
    (Lp.coeFn_compMeasurePreserving (sample hu n) hz).trans
      (hz.quasiMeasurePreserving.ae (sample_ae hu n))
  have hsum := (Lp.coeFn_add (sample hu n) R).trans ((sample_ae hu n).add hm)
  have hdiff := (Lp.coeFn_sub (roundSample hu n) (sample hu n + R)).trans
    ((roundSample_ae hu n).sub hsum)
  apply Lp.ext
  filter_upwards [hdiff, evaluation_ae hu (residual (3-Δ) n)] with ω h₁ h₂
  rw [h₁,h₂]
  have he : read c Δ n (zeroMirror ω) =
      (c • ω) (componentTest 0 (Collision.Mirror.reflect 0 (test (3-Δ) n))) := by
    change c * zeroMirror ω (componentTest 0 (test (3-Δ) n)) =
      c * ω (componentTest 0 (Collision.Mirror.reflect 0 (test (3-Δ) n)))
    exact congrArg (c * ·) (zeroMirror_component ω 0 _)
  have ht : componentTest (N := 2) 0 (residual (3-Δ) n) = componentTest 0 (round (3-Δ) n) -
      (componentTest 0 (test (3-Δ) n) +
        componentTest 0 (Collision.Mirror.reflect 0 (test (3-Δ) n))) := by
    simp only [residual, componentTest, map_sub, map_add]
  change (c • ω) (componentTest 0 (round (3-Δ) n)) -
    (read c Δ n ω + read c Δ n (zeroMirror ω)) = (c • ω) (componentTest 0 (residual (3-Δ) n))
  rw [he, ht, map_sub, map_add, read]

theorem round_limit (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    Tendsto (roundSample hu) atTop (𝓝 (wholeLp hu hz)) := by
  let R := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) zeroMirror hz
  have hh := sample_limit hu hΔ
  have hs : Tendsto (fun n => sample hu n + R (sample hu n)) atTop (𝓝 (wholeLp hu hz)) :=
    hh.add ((R.continuous.tendsto _).comp hh)
  have hsq : Tendsto (fun n => ‖evaluation hu (residual (3-Δ) n)‖ ^ 2) atTop (𝓝 0) :=
    (residual_kernel_limit hΔ).congr fun n => (evaluation_sq hu (residual (3-Δ) n)).symm
  have he : Tendsto (fun n => evaluation hu (residual (3-Δ) n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  rw [← zero_add (wholeLp hu hz)]
  refine (he.add hs).congr fun n => ?_
  rw [← sample_residual hu hz n]
  exact sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
