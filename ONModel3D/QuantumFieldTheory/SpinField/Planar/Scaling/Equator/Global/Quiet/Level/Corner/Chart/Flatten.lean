module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Sphere
public import UniqueCFT.Geometry.Pulse.FlatChannel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inversion at the lower pole maps the unit disk onto the upper half-plane.
On the boundary the horizontal coordinate distinguishes the two arcs cut
out by any other marked point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology

/-- Invert in the circle of radius √2 about the lower pole. -/
def flatten := circle (-I) (Real.sqrt 2)

theorem flatten_apply (z : ℂ) : flatten z = -I + (2:ℝ) • Corner.flip (z+I) := by
  rw [flatten,circle,Real.sq_sqrt zero_le_two,sub_neg_eq_add]

theorem flatten_twice (z : ℂ) : flatten (flatten z) = z := by
  rw [flatten_apply,flatten_apply,add_right_comm,neg_add_cancel,zero_add,flip_smul,flip_twice,
    smul_inv_smul₀ two_ne_zero,add_comm,add_neg_cancel_right]

theorem flatten_pole : flatten (-I) = -I := by
  rw [flatten_apply,neg_add_cancel,flip_zero,smul_zero,add_zero]

theorem image_flatten (A : Set ℂ) : flatten '' A = flatten ⁻¹' A :=
  congrFun (show Function.Involutive flatten from flatten_twice).image_eq_preimage_symm A

theorem continuousAt_flatten {z : ℂ} (hz : z ≠ -I) : ContinuousAt flatten z := by
  rw [show flatten = (fun y => -I + (2:ℝ) • Corner.flip (y+I)) from funext flatten_apply]
  have hi : ContinuousAt (fun y : ℂ => y+I) z := continuousAt_id.add continuousAt_const
  have hf : ContinuousAt (fun y : ℂ => Corner.flip (y+I)) z :=
    (continuousAt_flip (mt eq_neg_of_add_eq_zero_left hz)).comp_of_eq hi rfl
  exact (continuousAt_const (y := -I)).add ((continuousAt_const (y := (2:ℝ))).smul hf)

theorem open_flatten {A : Set ℂ} (ha : IsOpen A) (h : -I ∉ A) : IsOpen (flatten ⁻¹' A) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hne : z ≠ -I := by
    rintro rfl
    exact h (by rwa [mem_preimage,flatten_pole] at hz)
  exact (continuousAt_flatten hne).preimage_mem_nhds (ha.mem_nhds hz)

theorem distance_sq (z : ℂ) : ‖z+I‖ ^ 2 = ‖z‖ ^ 2 + 1 + 2*z.im := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
  ring

theorem flatten_real {z : ℂ} (hz : z ≠ -I) : ‖z+I‖ ^ 2 * (flatten z).re = 2*z.re := by
  have hn : z+I ≠ 0 := mt eq_neg_of_add_eq_zero_left hz
  rw [flatten_apply,flip_eq]
  simp only [Complex.add_re,Complex.neg_re,Complex.I_re,Complex.smul_re,smul_eq_mul,
    neg_zero,zero_add,add_zero]
  rw [mul_left_comm,mul_inv_cancel_left₀ (by positivity)]

theorem flatten_height {z : ℂ} (hz : z ≠ -I) :
    ‖z+I‖ ^ 2 * (flatten z).im = 1 - ‖z‖ ^ 2 := by
  have hn : z+I ≠ 0 := mt eq_neg_of_add_eq_zero_left hz
  rw [flatten_apply,flip_eq]
  simp only [Complex.add_im,Complex.neg_im,Complex.I_im,Complex.smul_im,smul_eq_mul]
  rw [mul_add,mul_left_comm _ (2:ℝ),mul_inv_cancel_left₀ (by positivity),distance_sq]
  ring

theorem flatten_mem {z : ℂ} : flatten z ∈ above 0 ↔ z ∈ ball 0 1 := by
  rw [mem_ball_zero_iff]
  change 0 < (flatten z).im ↔ _
  rcases eq_or_ne z (-I) with rfl | hz
  · simp [flatten_pole]
  have hn : z+I ≠ 0 := mt eq_neg_of_add_eq_zero_left hz
  have hp : 0 < ‖z+I‖^2 := by positivity
  rw [← mul_pos_iff_of_pos_left hp,flatten_height hz,sub_pos,
    ← sq_lt_sq₀ (norm_nonneg z) zero_le_one,one_pow]

theorem flatten_disk : flatten ⁻¹' ball 0 1 = above 0 := by
  ext z
  rw [mem_preimage,← flatten_mem,flatten_twice]

theorem dist_flatten {z w : ℂ} (hz : z ≠ -I) (hw : w ≠ -I) :
    dist (flatten z) (flatten w) = 2 * (dist z w / (‖z+I‖ * ‖w+I‖)) := by
  have hn {x : ℂ} (hx : x ≠ -I) : conj (x+I) ≠ 0 := by
    simpa only [ne_eq,map_eq_zero] using (show x + I ≠ 0 from mt eq_neg_of_add_eq_zero_left hx)
  rw [flatten_apply,flatten_apply,dist_add_left,dist_smul₀,Real.norm_of_nonneg zero_le_two,
    Corner.flip,Corner.flip,dist_inv_inv₀ (hn hz) (hn hw),Complex.dist_conj_conj,
    Complex.norm_conj,Complex.norm_conj,dist_add_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart
