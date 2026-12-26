module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Support.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Unit Euclidean separation controls the lattice separation of the
two centers. Each support patch takes at most one dyadic radius from
the resulting lower bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical Scaling.Collision QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {i k j b : ℕ} {X Y : Point 2} {o r : Site}

private theorem span (hxy : Critical.Interaction.radius (X - Y) = 1)
    (ho : Located j X o) (hr : Located j Y r) : Box.Span j (r - o) := by
  have hd := dist_dist_dist_le (latticePoint (step j).val o) (latticePoint (step j).val r) X Y
  rw [Real.dist_eq,abs_le] at hd
  simp only [dist_eq_norm] at hd
  rw [site_dist,step_eq,← div_eq_inv_mul,norm_sub_rev o r] at hd
  rw [Located,step_eq] at ho hr
  have hu := (norm_le_radius (X - Y)).trans_eq hxy
  have hl := hxy.ge.trans (Ring.radius_le_two_norm (X - Y))
  have h₁ : 3 / 8 ≤ ‖r - o‖ / (8 * (2 : ℝ) ^ j) := by linarith only [hd.1,hl,ho,hr]
  have h₂ : ‖r - o‖ / (8 * (2 : ℝ) ^ j) ≤ 3 := by linarith only [hd.2,hu,ho,hr]
  exact ⟨by linarith only [(le_div_iff₀ (by positivity)).mp h₁],
    by linarith only [(div_le_iff₀ (by positivity)).mp h₂]⟩

theorem separation (hxy : Critical.Interaction.radius (X - Y) = 1)
    (ho : Located j X o) (hr : Located j Y r) (hi : i + b + 10 ≤ j) (hk : k + b + 10 ≤ j) :
    Box.Span j (r - o) ∧ Cross j (patch i b o) (patch k b r) := by
  have hs := span hxy ho hr
  refine ⟨hs,fun x hx u hu => ?_⟩
  have hx' := ((mem_patch k b r x).mp hx).trans
    (pow_le_pow_right₀ one_le_two (show k + b ≤ j by omega))
  have hu' := ((mem_patch i b o u).mp hu).trans
    (pow_le_pow_right₀ one_le_two (show i + b ≤ j by omega))
  have hd := dist_dist_dist_le x u r o
  rw [Real.dist_eq,abs_le] at hd
  simp only [dist_eq_norm] at hd
  exact ⟨by linarith only [hd.1,hx',hu',hs.1],
    by linarith only [hd.2,hx',hu',hs.2,show 0 < (2 : ℝ) ^ j by positivity]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
