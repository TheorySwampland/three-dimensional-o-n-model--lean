module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Endpoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! For uniformly dominated positive spectra, decay of the unit-distance
Laplace reading implies decay against every integrable nonnegative window.
The bound is uniform over all spectra, including at high frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

open Filter MeasureTheory
open scoped Topology

def laplace (σ : Measure ℝ) : ℝ := ∫ x, Real.exp (-x) ∂σ

variable {ρ σ : Measure ℝ} {w : ℝ → ℝ}

private def excess (w : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max (w x - n * Real.exp (-x)) 0

private theorem excess_norm (hw : 0 ≤ w) (n : ℕ) (x : ℝ) :
    ‖excess w n x‖ ≤ w x := by
  have hp : 0 ≤ excess w n x := le_max_right _ _
  rw [Real.norm_of_nonneg hp]
  exact max_le (sub_le_self _ (by positivity)) (hw x)

private theorem excess_integrable (hw : 0 ≤ w) (hi : Integrable w ρ) (n : ℕ) :
    Integrable (excess w n) ρ := by
  refine hi.mono' ?_ (Eventually.of_forall (excess_norm hw n))
  have hc : Continuous (fun x : ℝ => (n : ℝ) * Real.exp (-x)) := by fun_prop
  exact (hi.aestronglyMeasurable.sub hc.aestronglyMeasurable).sup aestronglyMeasurable_const

private theorem excess_tendsto (hw : 0 ≤ w) (hi : Integrable w ρ) :
    Tendsto (fun n => ∫ x, excess w n x ∂ρ) atTop (𝓝 0) := by
  have ht (x : ℝ) : Tendsto (fun n => excess w n x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (w x / Real.exp (-x))] with n hn
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (Real.exp_pos _)).mp hn))).symm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := excess w) (f := fun _ => 0) w
    (fun n => (excess_integrable hw hi n).aestronglyMeasurable) hi
    (fun n => Eventually.of_forall (excess_norm hw n)) (Eventually.of_forall ht)

private theorem window_le (hw : 0 ≤ w) (hi : Integrable w ρ)
    (hs : σ ≤ ρ) (he : Integrable (fun x => Real.exp (-x)) σ) (n : ℕ) :
    (∫ x, w x ∂σ) ≤ (∫ x, excess w n x ∂ρ) + n * laplace σ := by
  have hx := excess_integrable hw hi n
  have hm := hx.mono_measure hs
  have hn := he.const_mul (n : ℝ)
  calc
    _ ≤ ∫ x, excess w n x + n * Real.exp (-x) ∂σ := by
      refine integral_mono (hi.mono_measure hs) (hm.add hn) fun x => ?_
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    _ ≤ _ := by
      rw [integral_add hm hn, integral_const_mul]
      exact add_le_add_left (integral_mono_measure hs
        (Eventually.of_forall fun _ => le_max_right _ _) hx) _

theorem window_tendsto (hw : 0 ≤ w) (hi : Integrable w ρ)
    {μ : ℕ → Measure ℝ} (hs : ∀ n, μ n ≤ ρ)
    (he : ∀ n, Integrable (fun x => Real.exp (-x)) (μ n))
    (ht : Tendsto (laplace ∘ μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w x ∂μ n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (integral_nonneg hw), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := ((excess_tendsto hw hi).eventually_lt_const hb).exists
  have hu := (ht.const_mul (k : ℝ)).const_add (∫ x, excess w k x ∂ρ)
  rw [mul_zero, add_zero] at hu
  filter_upwards [hu.eventually_lt_const hk] with n hn
  exact (window_le hw hi (hs n) (he n) k).trans_lt hn

theorem laplace_zero (hw : 0 ≤ w) (hi : Integrable w ρ)
    (hp : ∀ᵐ x ∂ρ, 0 < w x) (hs : σ ≤ ρ) (hz : (∫ x, w x ∂σ) = 0) :
    laplace σ = 0 := by
  have h := (integral_eq_zero_iff_of_nonneg hw (hi.mono_measure hs)).mp hz
  apply integral_eq_zero_of_ae
  filter_upwards [h, ae_mono hs hp] with x hx hx'
  exact (hx'.ne' hx).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace
end
