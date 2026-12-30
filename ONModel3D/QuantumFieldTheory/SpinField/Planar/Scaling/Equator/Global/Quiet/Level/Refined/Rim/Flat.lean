module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative bounds for the fixed inversion at the lower
pole. They are uniform for frames whose radius is at most the
radius of curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim

open Set Metric Filter MeasureTheory Real
open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Geometry.Pulse (above below)
open UniqueCFT.Modular.Inclusion (Ground)
open Strong.Opening (frameCharge)
open scoped ENNReal Topology Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {X Y N A B F : Set ℂ} {b c p z : ℂ} {s r t d R : ℝ}

open Complex (I)
open Corner.Chart (flatten flatten_apply flatten_twice flatten_pole flatten_disk flatten_height
  open_flatten dist_flatten placePlane placePlane_map)
variable {u : Circle}

theorem flat_zero : flatten 0 = I := by
  rw [flatten_apply,zero_add,Corner.flip_eq,Complex.norm_I,one_pow,inv_one,one_smul,
    two_smul,← add_assoc,neg_add_cancel,zero_add]

theorem pole_dist : dist (-I) I = 2 := by
  rw [dist_eq_norm,show -I-I = -(I+I) by ring,norm_neg,← two_smul ℝ I,norm_smul,
    Complex.norm_I,mul_one,Real.norm_of_nonneg zero_le_two]

theorem flat_eq (hz : z ≠ -I) : dist (flatten z) I * ‖z+I‖ = 2*‖z‖ := by
  have hn : z + I ≠ 0 := mt eq_neg_of_add_eq_zero_left hz
  have hd := dist_flatten hz (show (0:ℂ) ≠ -I by simp)
  rw [flat_zero,zero_add,Complex.norm_I,mul_one,dist_zero_right] at hd
  rw [hd,mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]

theorem pole_miss (hs : s ≤ 1) : -I ∉ ball I s := by
  rw [mem_ball,pole_dist]
  linarith only [hs]

theorem point_miss (hs : s ≤ 1) (hz : flatten z ∈ ball I s) : z ≠ -I := by
  rintro rfl
  rw [flatten_pole] at hz
  exact pole_miss hs hz

theorem flat_lower (hs : s ≤ 1) (hz : flatten z ∈ ball I s) :
    ‖z‖ ≤ dist (flatten z) I := by
  have he := flat_eq (point_miss hs hz)
  have hl := norm_add_le z I
  rw [Complex.norm_I] at hl
  have ht := (mem_ball.mp hz).le.trans hs
  linarith only [he,mul_le_mul_of_nonneg_left hl (show 0 ≤ dist (flatten z) I from dist_nonneg),
    mul_le_mul_of_nonneg_right ht (norm_nonneg z)]

theorem flat_bounded (hs : s ≤ 1) : Bornology.IsBounded (flatten ⁻¹' ball I s) :=
  isBounded_iff_forall_norm_le.mpr ⟨s,fun _ hz =>
    (flat_lower hs hz).trans (mem_ball.mp hz).le⟩

theorem place_norm (u : Circle) (hs : 0 < s) (z : ℂ) : ‖placePlane s u z‖ = s*‖z‖ := by
  rw [placePlane,norm_smul,Real.norm_of_nonneg hs.le,LinearIsometryEquiv.norm_map]

theorem flat_inside (u : Circle) (hs : 0 < s) (hu : s ≤ 1)
    (hz : z ∈ ball 0 (1/8:ℝ)) : flatten (placePlane s u z) ∈ ball I s := by
  let w := placePlane s u z
  have hw : ‖w‖ < s/8 := by
    unfold w
    rw [place_norm u hs]
    linarith only [mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hs]
  have hn : w ≠ -I := by
    intro h
    rw [h,norm_neg,Complex.norm_I] at hw
    linarith only [hw,hu]
  have hl := norm_add_le (w+I) (-w)
  rw [show w+I + -w = I by ring,Complex.norm_I,norm_neg] at hl
  have hp : 1/2 < ‖w+I‖ := by linarith only [hl,hw,hu]
  have he : dist (flatten w) I * ‖w+I‖ < s * ‖w+I‖ := by
    rw [flat_eq hn]
    linarith only [hw,hs,mul_lt_mul_of_pos_left hp hs]
  exact mem_ball.mpr ((mul_lt_mul_iff_left₀ ((by norm_num : (0:ℝ) < 1/2).trans hp)).mp he)

theorem flat_out (hz : z ≠ -I) : flatten z ∈ (closedBall 0 1)ᶜ ↔ z.im < 0 := by
  have hn : flatten z ≠ -I := fun he => hz (by rw [← flatten_twice z,he,flatten_pole])
  have hh : flatten z+I ≠ 0 := mt eq_neg_of_add_eq_zero_left hn
  have hp : 0 < ‖flatten z+I‖^2 := by positivity
  have he := flatten_height hn
  rw [flatten_twice] at he
  rw [mem_compl_iff,mem_closedBall_zero_iff,not_le,
    ← sq_lt_sq₀ zero_le_one (norm_nonneg _),one_pow]
  constructor
  · intro h
    exact neg_of_mul_neg_right (by linarith only [he,h]) hp.le
  · intro h
    linarith only [he,mul_neg_of_pos_of_neg hp h]

def Oriented (N : Set ℂ) (s : ℝ) (u : Circle) : Prop :=
  ∀ z, placePlane s u z ≠ -I → (flatten (placePlane s u z) ∈ N ↔ z ∈ above 0)

theorem oriented (hs : 0 < s) (h : N = ball 0 1 ∨ N = (closedBall 0 1)ᶜ) :
    ∃ u : Circle, Oriented N s u := by
  rcases h with rfl|rfl
  · refine ⟨1,fun z _ => ?_⟩
    have he : flatten (placePlane s 1 z) ∈ ball 0 1 ↔ placePlane s 1 z ∈ above 0 := by
      exact Set.ext_iff.mp flatten_disk (placePlane s 1 z)
    rw [he]
    simp only [placePlane,rotation_apply,Circle.coe_one,one_mul,above,mem_ofPred_eq,
      Complex.smul_im,smul_eq_mul,mul_pos_iff_of_pos_left hs]
  refine ⟨-1,fun z hz => ?_⟩
  rw [flat_out hz]
  simp only [placePlane,rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul,above,mem_ofPred_eq,
    Complex.smul_im,smul_eq_mul,Complex.neg_im,mul_neg,neg_neg_iff_pos,mul_pos_iff_of_pos_left hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim
