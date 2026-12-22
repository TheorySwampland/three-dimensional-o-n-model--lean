module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Envelope

/-! All moving box sums converge against the same magnetic profile. The denominator is the actual reference box on the selected sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume

open Filter MeasureTheory QFTInfra.Foundation Threshold Spatial
open Long.Profile (Selected)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Charge.Tail (radius)
open NearLeg (cast_radius)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Point 2}
    {i m r R : ℕ} {x : Site} {a C t η : ℝ}

variable {r : α → ℕ}

theorem support (i m : ℕ) (hm : (m:ℝ)/2^i < t + 1)
    (hx : index i X ∈ box m) : X ∈ Metric.ball 0 (t+2) := by
  rw [Metric.mem_ball,dist_zero_right]
  have h := norm_le_norm_sub_add X (point i (index i X))
  rw [norm_sub_rev] at h
  have hu : unit i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  linarith only [h,(snap i X).trans hu,((mem_iff i m X).mp hx).trans_lt hm]

theorem window_bound (hC : 0 < C) (h : ∀ X : Point 2, X ≠ 0 → |density ν i X| ≤ major C X)
    (hm : (m:ℝ)/2^i < t + 1) :
    ∀ᵐ X, ‖window ν i m X‖ ≤ (Metric.ball 0 (t+2)).indicator (major C) X := by
  filter_upwards [off] with X hx
  rw [window,cut,Real.norm_eq_abs]
  by_cases he : index i X ∈ box m
  · rw [ite_eq_left he,Set.indicator_of_mem (support i m hm he)]
    exact h X hx
  rw [ite_eq_right he,abs_zero]
  exact Set.indicator_nonneg (fun x _ => by unfold major; positivity) X

variable [f.IsCountablyGenerated]

theorem tendsto_mass (h : Limit.Joint ν η f v) (hη : 0 ≤ η)
    (hr : Tendsto (fun a => (r a:ℝ)/2^(v a)) f (𝓝 t)) :
    Tendsto (fun a => boxSum ν (r a) / (((2:ℝ)^(v a))^3 * axial ν (2^(v a))))
      f (𝓝 (mass ν f v t)) := by
  obtain ⟨C,hC,he⟩ := dominates h hη
  simp_rw [← integral_window,mass,← integral_indicator measurableSet_ball]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Metric.ball 0 (t+2)).indicator (major C))
    (.of_forall fun a => (integrable ν _ _).aestronglyMeasurable) ?_
    ((integrable_major C _).integrable_indicator measurableSet_ball) ?_
  · filter_upwards [he,hr.eventually (gt_mem_nhds (by linarith : t < t + 1))] with a ha hr'
    exact window_bound hC ha hr'
  filter_upwards [off,avoid t] with X hx hs
  exact window_limit h hr hx hs

theorem unit_mass (h : Limit.Joint ν η f v) (hη : 0 ≤ η) :
    Tendsto (fun a => boxSum ν (2^(v a)) / (((2:ℝ)^(v a))^3 * axial ν (2^(v a))))
      f (𝓝 (mass ν f v 1)) := by
  apply tendsto_mass h hη
  simpa using (tendsto_const_nhds (f := f) (x := (1:ℝ)))

theorem ratio [f.NeBot] (h : Limit.Joint ν η f v) (hη : 0 ≤ η)
    (hr : Tendsto (fun a => (r a:ℝ)/2^(v a)) f (𝓝 t)) :
    Tendsto (fun a => boxSum ν (r a) / boxSum ν (2^(v a))) f
      (𝓝 (mass ν f v t / mass ν f v 1)) := by
  refine ((tendsto_mass h hη hr).div (unit_mass h hη)
    (mass_pos h hη zero_lt_one).ne').congr' (.of_forall fun a => ?_)
  rw [Pi.div_apply, div_div_div_cancel_right₀ (by have := axial_pos h.free (2^(v a)); positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume
end
