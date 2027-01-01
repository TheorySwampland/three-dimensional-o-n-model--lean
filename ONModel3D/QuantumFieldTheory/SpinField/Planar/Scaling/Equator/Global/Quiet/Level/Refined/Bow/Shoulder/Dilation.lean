module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Stretch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Shoulder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the planar displacement of a point in the
spherical shoulder, uniformly in the latitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Set Metric Real Biarc
open Strong.Chord (distance_sq)
open Latitude (belt widths)
open Bow.Fan (zoom)

theorem chart_bound {p y : ℂ} (hp : ‖p‖ ≤ 2) (hy : ‖stereo y-stereo p‖ ≤ 1/10) :
    ‖y‖ ≤ 3 := by
  have hp' : ‖stereo p-stereo 0‖ ≤ 3/2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2),
      distance_sq,sub_zero,norm_zero,div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2]
  have he : ‖stereo y-stereo 0‖ ≤ 8/5 := by
    linarith only [hp',hy,norm_sub_le_norm_sub_add_norm_sub (stereo y) (stereo p) (stereo 0)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [distance_sq,sub_zero,norm_zero,div_le_iff₀ (by positivity)] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).mp (by linarith only [hh])

theorem chart_lower {p y : ℂ} (hp : ‖p‖ ≤ 2) (hy : ‖stereo y-stereo p‖ ≤ 1/10) :
    dist y p ≤ 4*‖stereo y-stereo p‖ := by
  have hy' := chart_bound hp hy
  have h₁ : 4+‖y‖^2 ≤ 13 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) hy' 2]
  have h₂ : 4+‖p‖^2 ≤ 8 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2]
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
  rw [dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4*‖stereo y-stereo p‖),
    mul_pow,distance_sq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg ‖y-p‖),sq_nonneg ‖y-p‖]

def scaled (θ r : ℝ) (x : ℂ) := stereo (Level.orbit (θ,r) • x)

theorem near_chart {θ r : ℝ} {x p : ℂ} (ht : θ ∈ belt) (hr : r ∈ widths)
    (hp : ‖p‖ ≤ 2/3) (hy : ‖scaled θ r x-scaled θ r p‖ ≤ 1/10) :
    dist x p ≤ 4*‖scaled θ r x-scaled θ r p‖ := by
  have ho := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have hh : ‖Level.orbit (θ,r) • p‖ ≤ 2 := by
    rw [norm_smul,Real.norm_of_nonneg ho.le]
    linarith only [mul_le_mul (zoom ht hr).2 hp (norm_nonneg _) (by norm_num)]
  have hi := chart_lower hh hy
  rw [dist_smul₀,Real.norm_of_nonneg ho.le] at hi
  exact (le_mul_of_one_le_left dist_nonneg (zoom ht hr).1).trans hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
