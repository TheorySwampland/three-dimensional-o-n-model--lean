module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Approx.Diagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integrated variable sensor approximates the
diagonal at a uniform, explicitly polynomial price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open Equator.Quiet.Profile.Insertion (kernel)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Approx

variable {A C h : ℝ} {F : Point 2 → Point 2 → ℝ} {b : Point 2 → ℝ}
    {q : Point 2 → Point 2} {y z p : Point 2}

def loss (C : ℝ) :=
  128*C*volume.real (closedBall (0:Point 2) 768)*volume.real (closedBall (0:Point 2) 1)

theorem Data.diagonal (d : Data A h F b q) :
    Integrable (fun z => F z z) := by
  have hc : Continuous (fun z => F z z) :=
    d.continuous.comp (continuous_id.prodMk continuous_id)
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Point 2) A) ?_)
  exact fun z hz => mem_closedBall.mpr (by rw [dist_zero_right]; exact d.compact z z hz)

theorem Data.error (d : Data A h F b q) (hc : 1 ≤ C) (hf : UniformForm C) :
    |(∫ y, ∫ z, sample F b q h y z) - ∫ z, F z z| ≤ loss C * A^7 * √h := by
  have hi := d.integrable_sample
  have ha := d.radius
  have hm : Integrable (fun z => ∫ y, sample F b q h y z) := hi.swap.integral_prod_left
  rw [integral_integral_swap hi,← integral_sub hm d.diagonal]
  let S := closedBall (0:Point 2) (2*A)
  let f := fun z => (∫ y, sample F b q h y z) - F z z
  have he : (∫ z in S, f z) = ∫ z, f z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => d.beyond ?_
    exact lt_of_not_ge (by simpa only [S,mem_closedBall,dist_zero_right] using hz)
  change |∫ z, f z| ≤ _
  rw [← he,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    (fun z _ => (Real.norm_eq_abs _).le.trans (d.line hc hf z))).trans_eq ?_
  unfold loss
  rw [Measure.addHaar_real_closedBall' volume 0 (by positivity : 0 ≤ 2*A),
    show Module.finrank ℝ (Point 2) = 3 by simp [Point]]
  ring

theorem uniform : ∃ K ≥ (1:ℝ), ∀ {A h F b q}, Data A h F b q →
    |(∫ y, ∫ z, sample F b q h y z) - ∫ z, F z z| ≤ K*A^7*√h := by
  obtain ⟨C,hc,hf⟩ := uniform_form
  refine ⟨max 1 (loss C),le_max_left ..,fun {A h F b q} d => (d.error hc hf).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
    (pow_nonneg d.radius.le _)) (sqrt_nonneg _)

end Approx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
