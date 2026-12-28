module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Box

/-! A single larger dyadic box controls every deficit in a finite
list of offsets and box enlargements. The charge gap is measured at
that fixed offset, independent of the position of the list. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment

open Critical NonGaussian NonGaussian.Mesh StatisticalMechanics.PhaseDiagram
open NonGaussian.Long.Profile (deficitAt)
open NonGaussian.Long.Margin (quad)
open NonGaussian.Threshold (free_at_chi betaChi_pos)
open Scaling.Thermal.Length (Band)
open Scaling.Thermal.Length.Marked.Series (deficit_mono)
open Scaling.Thermal.Length.Newton.Deficit (variance_upper)

local notation "ν" => XY.freeState betaChi

private theorem variance (β : Band) (hβ : β.val = betaChi)
    {r R m d : ℕ} (hr : 0 < r) (hm : 0 < m) (hd : m ≤ 2^d) (he : R = m*r) :
    boxVariance ν R ≤
      (54 * slidingConstant * ((↑(2^d:ℕ):ℝ)^5 * slidingConstant)) *
      ((r:ℝ)^3 * boxSum ν r) := by
  have hR : 1 ≤ R := he.symm ▸ Nat.mul_pos hm hr
  have hs := slidingConstant_pos
  have hv := variance_upper β hR
  unfold Scaling.Thermal.Length.X at hv
  rw [hβ] at hv
  have ht := Charge.box_scale free_at_chi hm hr
  have hp := NonGaussian.Threshold.boxSum_pos free_at_chi r
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd : (m:ℝ) ≤ ↑(2^d : ℕ)) 5)
      hs.le) (show 0 ≤ (r:ℝ)^3 * boxSum ν r by positivity)
  refine hv.trans ?_
  change 54 * slidingConstant * (R:ℝ)^3 * boxSum ν R ≤ _
  rw [he,mul_assoc (54 * slidingConstant),mul_assoc (54 * slidingConstant)]
  exact mul_le_mul_of_nonneg_left (ht.trans hu) (by positivity)

theorem gap (q : ℕ) : ∃ d : ℕ, ∃ ε > (0:ℝ), ∀ v j k : ℕ, j ≤ q → k ≤ q →
    1/((q:ℝ)+1) ≤ deficitAt ν (k+1) (v+j) →
    ε ≤ Charge.gap ν (2^(v+d)) := by
  let d := 2*q+1
  let β : Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  let C := 54 * slidingConstant * ((↑(2^d:ℕ):ℝ)^5 * slidingConstant)
  have hs := slidingConstant_pos
  have hc : 0 < C := by unfold C; positivity
  let t := 1 / ((q:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨d,t / (8*C^2),by positivity,fun v j k hj hk h => ?_⟩
  let r := (2:ℕ)^(v+j)
  let R := (2:ℕ)^(v+d)
  let m := (2:ℕ)^(d-j)
  have hr : 0 < r := by unfold r; positivity
  have hR : 0 < R := by unfold R; positivity
  have hm : 0 < m := by unfold m; positivity
  have he : R = m*r := by unfold R m r; rw [← pow_add]; congr 1; unfold d; omega
  have hd : m ≤ 2^d := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hm' : k+1 ≤ m :=
    k.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      (show k ≤ d-j by unfold d; omega))
  have hle : (k+1)*r ≤ R := (Nat.mul_le_mul_right r hm').trans_eq he.symm
  have hb := NonGaussian.Threshold.boxSum_pos free_at_chi r
  have hV : 0 < boxVariance ν R := by
    have hp := NonGaussian.Threshold.boxSum_pos free_at_chi R
    exact lt_of_lt_of_le (by positivity) ((Scaling.Thermal.Length.input β).boxVariance_lower R)
  have hv : boxVariance ν R ≤ C * ((r:ℝ)^3 * boxSum ν r) :=
    variance β rfl hr hm hd he
  rw [deficitAt,quad,Charge.sum_deficit_eq free_at_chi] at h
  change t ≤ (8/3 * boxDeficit ν ((k+1)*r)) / ((r:ℝ)^3 * boxSum ν r)^2 at h
  rw [le_div_iff₀ (by positivity)] at h
  have hg : Charge.gap ν R = boxDeficit ν R / boxVariance ν R^2 / 3 :=
    Scaling.Thermal.Length.gap_eq β hR
  change t / (8*C^2) ≤ Charge.gap ν R
  rw [hg,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV.le hv 2) (by positivity :
    0 ≤ t / (8*C^2)*3)).trans ?_
  calc
    _ = 3/8 * (t * ((r:ℝ)^3 * boxSum ν r)^2) := by field_simp
    _ ≤ 3/8 * (8/3 * boxDeficit ν ((k+1)*r)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = boxDeficit ν ((k+1)*r) := by ring
    _ ≤ boxDeficit ν R := deficit_mono β hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment
