module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip
public import Mathlib.MeasureTheory.Function.L2Space
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bring a bounded test and a clipped approximation through an (L^2) limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory
open Network.Eliminate.Origin.Point.Trim (clip)

theorem clip_limit {T a : ℝ} (hT : 0 ≤ T) (ha : |a| ≤ T) (k : ℕ) (x y b : ℝ) :
    |a - clip T b| ^ k ≤ |x - y| ^ k +
      ((k : ℝ) * (2 * T) ^ (k - 1)) * (|a - x| + |b - y|) := by
  let v := |a - clip T b|
  let w := |x - y|
  let d := |a - x| + |b - y|
  have hv : 0 ≤ v := abs_nonneg _
  have hw : 0 ≤ w := abs_nonneg _
  have hd : 0 ≤ d := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC : 0 ≤ (k : ℝ) * (2 * T) ^ (k - 1) := by positivity
  change v ^ k ≤ w ^ k + ((k : ℝ) * (2 * T) ^ (k - 1)) * d
  by_cases h : v ≤ w
  · exact (pow_le_pow_left₀ hv h k).trans (le_add_of_nonneg_right (mul_nonneg hC hd))
  have hbounded : v ≤ 2 * T :=
    (abs_sub _ _).trans ((add_le_add ha (clip_le hT b)).trans_eq (by ring))
  have hac : clip T a = a := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp ha
    rw [clip, min_eq_right hhi, max_eq_right hlo]
  have hab := clip_dist T a b
  rw [hac] at hab
  have htri : |a - b| ≤ w + d := by
    have h₁ := abs_sub_le a x b
    have h₂ := abs_sub_le x y b
    rw [abs_sub_comm y b] at h₂
    dsimp [w, d]
    linarith only [h₁, h₂]
  have hd' : |v - w| ≤ d := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    exact sub_le_iff_le_add.mpr ((hab.trans htri).trans_eq (add_comm w d))
  have hp := (le_abs_self (v ^ k - w ^ k)).trans (abs_pow_sub_pow_le v w k)
  rw [abs_of_nonneg hv, abs_of_nonneg hw, max_eq_left (le_of_not_ge h)] at hp
  have hz : v ^ k - w ^ k ≤ ((k : ℝ) * (2 * T) ^ (k - 1)) * d := calc
    _ ≤ |v - w| * (k : ℝ) * v ^ (k - 1) := hp
    _ ≤ d * (k : ℝ) * (2 * T) ^ (k - 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _))
        (pow_le_pow_left₀ hv hbounded _) (pow_nonneg hv _) (mul_nonneg hd (Nat.cast_nonneg _))
    _ = _ := by ring
  exact (sub_le_iff_le_add.mp hz).trans_eq (add_comm _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integral_abs_sub_le (F X : Lp ℝ 2 μ) :
    (∫ ω, |F ω - X ω| ∂μ) ≤ ‖F - X‖ := by
  have he : (fun ω => |F ω - X ω|) =ᵐ[μ] fun ω => |(F - X) ω| := by
    filter_upwards [Lp.coeFn_sub F X] with ω h
    exact (congrArg abs h).symm
  rw [integral_congr_ae he]
  simp only [← Real.norm_eq_abs]
  rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable (F - X)), ← toReal_eLpNorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp (F - X)).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

theorem clip_limit_lp (F G X Y : Lp ℝ 2 μ) {T : ℝ} (hT : 0 ≤ T) (k : ℕ)
    (hF : ∀ᵐ ω ∂μ, |F ω| ≤ T) (hXY : Integrable (fun ω => |X ω - Y ω| ^ k) μ) :
    (∫ ω, |F ω - clip T (G ω)| ^ k ∂μ) ≤
      (∫ ω, |X ω - Y ω| ^ k ∂μ) +
        ((k : ℝ) * (2 * T) ^ (k - 1)) * (‖F - X‖ + ‖G - Y‖) := by
  let C := (k : ℝ) * (2 * T) ^ (k - 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hFX : Integrable (fun ω => |F ω - X ω|) μ :=
    (((Lp.memLp F).sub (Lp.memLp X)).integrable one_le_two).abs
  have hGY : Integrable (fun ω => |G ω - Y ω|) μ :=
    (((Lp.memLp G).sub (Lp.memLp Y)).integrable one_le_two).abs
  have hh : Integrable (fun ω => C * (|F ω - X ω| + |G ω - Y ω|)) μ :=
    (hFX.add hGY).const_mul C
  refine (integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (abs_nonneg _) _)
    (hXY.add hh) (hF.mono fun ω hω => clip_limit hT hω k (X ω) (Y ω) (G ω))).trans ?_
  change (∫ ω, |X ω - Y ω| ^ k + C * (|F ω - X ω| + |G ω - Y ω|) ∂μ) ≤ _
  rw [integral_add hXY hh, integral_const_mul, integral_add hFX hGY]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (integral_abs_sub_le F X) (integral_abs_sub_le G Y)) hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
