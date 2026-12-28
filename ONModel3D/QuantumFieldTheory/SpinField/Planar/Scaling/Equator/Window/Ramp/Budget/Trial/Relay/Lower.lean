module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform lower bound on both singular values with the actual
lattice units. The smallness threshold is independent of the two radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (axial boxSum_mono)
open Plan.Scale (Growth leg leg_pos leg_sq)
open scoped InnerProductSpace

variable {μ ν : ProbabilityMeasure (SpinConfiguration 2)} {α C K ω : ℝ}
  {R l : ℕ} {o : Site}

/-- Fixed-ratio comparison requires only the two comparisons to box density. -/
theorem eight_leg (a : Growth ν α C) (hR : 1 ≤ R) :
    leg ν R ≤ 32 * C * leg ν (8 * R) := by
  have hC := a.constant_pos
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have h := (a.volume hR).1.trans (mul_le_mul_of_nonneg_left
    ((boxSum_mono a.free (show R ≤ 8 * R by omega)).trans (a.volume (by omega)).2) hC.le)
  have he := leg_pos a.free (8 * R)
  apply le_of_sq_le_sq _ (by positivity)
  rw [leg_sq a.free, mul_pow, leg_sq a.free]
  refine le_of_mul_le_mul_left (h.trans ?_) (by positivity)
  push_cast
  have ha := NonGaussian.Threshold.axial_nonneg a.free (8 * R)
  nlinarith only [show 0 ≤ C ^ 2 * (R : ℝ) ^ 3 * axial ν (8 * R) by positivity]

theorem trial_square (a : Growth ν α C) (hl : 1 ≤ l)
    (hp : PairBound μ ν (offset o l)) (ω : ℝ) :
    (∫ σ, ‖reading (offset o l) (ω / leg ν l) σ‖ ^ 2 ∂μ.toMeasure) ≤
      4096 * C * ω ^ 2 := by
  have hC := a.constant_pos
  have hL := leg_pos a.free l
  have hn : (0 : ℝ) < (offset o l).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (offset_nonempty _ _))
  refine (hp.square a.free (fun _ hx _ hy => offset_sub hx hy) _).trans ?_
  rw [div_le_iff₀ hn]
  refine (mul_le_mul_of_nonneg_left (a.volume hl).2 (sq_nonneg _)).trans ?_
  rw [← leg_sq a.free]
  calc
    _ = C * ω ^ 2 * (l : ℝ) ^ 3 := by field_simp
    _ ≤ C * ω ^ 2 * (4096 * ((offset o l).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (offset_card_real o l) (by positivity)
    _ = _ := by ring

/-- A lower singular value at the actual pair of radii. The coefficient
uses the doubled convention of `wire`. -/
theorem coefficient_lower (a : Growth ν α C) (hl : 1 ≤ l) (hR : l ≤ R)
    (hp : PairBound μ ν (offset o l)) (hm : ResamplesWindow betaChi (move o (box l)) μ)
    (hK : 0 ≤ K) (hw : ∀ x, |wire betaChi μ (move o (box R)) (move o (box l)) x 0| ≤
      K * leg ν R / leg ν l) (hω : 0 < ω) (hs : 2097152 * K * C ^ 2 * ω ≤ 1) :
    (128 * C)⁻¹ * ω * leg ν R / leg ν l ≤
      coefficient betaChi (move o (box R)) (offset o l) (ω / leg ν l) := by
  have hc := a.constant_pos
  have hL := leg_pos a.free l
  have hD := leg_pos a.free R
  have hA : move o (box l) ⊆ move o (box R) :=
    Prediction.move_inside (by rw [Prediction.gap_self, zero_add]; exact hR)
  have hM := aligned_lower a.free o (hl.trans hR) ((offset_subset o l).trans hA)
    (offset_nonempty _ _) (div_pos hω hL).le
  change ω / leg ν l * (leg ν (8 * R) / 2) ≤ _ at hM
  have hm' : 2 * ((128 * C)⁻¹ * ω * leg ν R / leg ν l) ≤
      alignedMean betaChi (move o (box R)) (reading (offset o l) (ω / leg ν l)) := by
    refine le_trans ?_ hM
    calc
      _ = ω / leg ν l * (leg ν R / (32 * C) / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact eight_leg a (hl.trans hR)))
        (by norm_num)) (by positivity)
  have he := coefficient_error hm hA (offset_subset o l) (ω / leg ν l) hw
  have he' := he.trans (mul_le_mul_of_nonneg_left (trial_square a hl hp ω) (by positivity))
  have hb : 4 * (K * leg ν R / leg ν l) * (4096 * C * ω ^ 2) ≤
      (128 * C)⁻¹ * ω * leg ν R / leg ν l := by
    calc
      _ = (128 * C)⁻¹ * ω * leg ν R / leg ν l * (2097152 * K * C ^ 2 * ω) := by
        field_simp
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hs
  linarith only [hm', (abs_le.mp (he'.trans hb)).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
