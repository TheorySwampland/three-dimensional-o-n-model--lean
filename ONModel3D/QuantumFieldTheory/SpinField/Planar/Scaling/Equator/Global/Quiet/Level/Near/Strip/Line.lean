module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Strip.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-dimensional energy for the two power orders. We split
according to the ratio of the separation to both radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Strip

open MeasureTheory Set Real Filter

variable {r s e x y : ℝ}

def pair (e r s : ℝ) (z : ℝ × ℝ) :=
  |z.1-z.2|^(-e) * (profile r s z.1 * profile r s z.2)

theorem pair_nonneg (e r s : ℝ) (z : ℝ × ℝ) : 0 ≤ pair e r s z :=
  mul_nonneg (by positivity) (mul_nonneg (profile_nonneg ..) (profile_nonneg ..))

@[fun_prop]
theorem measurable_pair (e r s : ℝ) : Measurable (pair e r s) := by
  unfold pair
  fun_prop

theorem local_eq (e r s : ℝ) (hx : x ≠ 0) (hh : |x-y| ≤ |x|) :
    localKernel e r s x y = profile r s x ^ 2 * |x-y|^(-e) := by
  have hl : |(x-y)/x| ≤ 1 := by rw [abs_div]; exact (div_le_one (abs_pos.mpr hx)).mpr hh
  have hp : |x| ^ (-e) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hx) _).ne'
  have hφ : profile e 1 ((x-y)/x) = |(x-y)/x| ^ (-e) := by
    rw [profile,max_eq_left hl,one_rpow,mul_one]
  rw [localKernel,hφ,abs_div,div_rpow
    (abs_nonneg _) (abs_nonneg _),mul_assoc,mul_div_cancel₀ _ hp]

theorem remote (he : 0 < e) (hx : x ≠ 0) (hy : y ≠ 0)
    (hh : ¬ (|x-y| ≤ |x| ∧ |x-y| ≤ |y|)) :
    |x-y|^(-e) ≤ (2:ℝ)^e * (|x|^(-(e/2)) * |y|^(-(e/2))) := by
  have h₁ : |x| ≤ 2*|x-y| ∧ |y| ≤ 2*|x-y| := by
    have ha := abs_sub_abs_le_abs_sub x y
    have hb := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm y x] at hb
    rcases le_or_gt |x-y| |x| with h|h
    · have h' := lt_of_not_ge fun h' => hh ⟨h,h'⟩
      constructor <;> linarith only [h',ha,abs_nonneg y]
    constructor <;> linarith only [h,hb,abs_nonneg x]
  have hp := abs_pos.mpr hx
  have hq := abs_pos.mpr hy
  have hd : 0 < |x-y| := by linarith only [hp,h₁.1]
  have hg := mul_le_mul
    (rpow_le_rpow_of_nonpos hp h₁.1 (show -(e/2) ≤ 0 by linarith only [he]))
    (rpow_le_rpow_of_nonpos hq h₁.2 (show -(e/2) ≤ 0 by linarith only [he]))
    (by positivity) (by positivity)
  rw [← rpow_add (show 0 < 2*|x-y| by positivity),show -(e/2)+ -(e/2) = -e by ring,
    mul_rpow zero_le_two hd.le,rpow_neg zero_le_two] at hg
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^e)).mp hg

theorem pair_le (he : 0 < e) (hx : x ≠ 0) (hy : y ≠ 0) :
    pair e r s (x,y) ≤ localKernel e r s x y + localKernel e r s y x +
      (2:ℝ)^e * ((profile r s x * |x|^(-(e/2))) * (profile r s y * |y|^(-(e/2)))) := by
  have hp := profile_nonneg r s x
  have hq := profile_nonneg r s y
  by_cases hh : |x-y| ≤ |x| ∧ |x-y| ≤ |y|
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [local_eq _ _ _ hx hh.1,local_eq _ _ _ hy (by rw [abs_sub_comm y x]; exact hh.2),
      abs_sub_comm y x]
    rw [pair]
    dsimp only
    rw [← add_mul,mul_comm (|x-y|^(-e))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith only [sq_nonneg (profile r s x-profile r s y),sq_nonneg (profile r s x),
      sq_nonneg (profile r s y)]
  refine le_add_of_nonneg_of_le (add_nonneg (local_nonneg ..) (local_nonneg ..)) ?_
  exact (mul_le_mul_of_nonneg_right (remote he hx hy hh) (mul_nonneg hp hq)).trans_eq (by ring)

theorem integrable_pair (he : e ∈ Ioo (0:ℝ) 1) (hr : r+e/2 < 1) (hs : 1 < r+e/2+s) :
    Integrable (pair e r s) := by
  have hl := local_integrable he hr hs
  have hi := profile_first hr hs
  rw [Measure.volume_eq_prod] at hl ⊢
  refine ((hl.add hl.swap).add ((hi.mul_prod hi).const_mul ((2:ℝ)^e))).mono'
    (measurable_pair ..).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ)),
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0:ℝ))] with z hz hz'
  rw [norm_of_nonneg (pair_nonneg ..)]
  exact pair_le he.1 hz hz'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Strip
end
