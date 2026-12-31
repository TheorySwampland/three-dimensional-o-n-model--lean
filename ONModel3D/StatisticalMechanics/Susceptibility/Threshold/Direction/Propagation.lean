module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Mirror
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Resample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Cap

/-! The first use of the odd estimate. Resampling the starting box
replaces the unbounded input moment by the norm of its prediction.
For nearby radii a comparison of nested predictions suffices. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Detect (Row prediction freeCube wall_dependsOn prediction_resample)
open Heated.Rigid.Truncate (high high_nonneg prediction_le_high)
open Synchronous (Reading)
open Determinant (predict)
open scoped ENNReal

variable {β : ℝ} {ν : Law} {b : Bool} {P : ℕ} [NonGaussian.IsBoundaryPhase β]

theorem WallPower.first (hw : WallPower β ν b) (hν : Row β ν)
    (ha : Determinant.AxialPower β) (hP : 6 ≤ P) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ r : ℕ in atTop, ∀ (d : Fin 3) (X : Reading),
      Signed b d X → DependsOn X (box r : Set Site) → ∀ n : ℕ, r ≤ n →
        prediction β X n ≤ C * weight ν b r n * high β P X r := by
  obtain ⟨W,hW,hw⟩ := hw
  obtain ⟨b₀,F,hF,hf⟩ := Moment.compare
  obtain ⟨M,hM⟩ := growth hν.free ha
  obtain ⟨D,hD,hd⟩ := Detect.nested Planar.Current.bounded_twist
  let C := max 1 (max (W*F) (D*(M*(2:ℝ)^(7/4:ℝ))))
  refine ⟨C,le_max_left ..,?_⟩
  filter_upwards [hw,eventually_ge_atTop b₀,eventually_gt_atTop 0] with r hwr hr₀ hr d X hs hx n hn
  have hP' : 0 < P := by omega
  have hn' : 0 < n := by omega
  rcases le_or_gt (2*r) n with hl | hl
  · let Y := predict β (box (r-1)) X
    have hY : DependsOn Y (box r : Set Site) :=
      (wall_dependsOn (β := β) hr X.continuous.measurable hx).mono
        (Finset.coe_subset.mpr Finset.sdiff_subset)
    have hi : moment (freeCube β (2*r)) 6 Y ≤ F * high β P X r := by
      rw [Reverse.high_eq _ _ _ hP']
      refine (Reverse.moment_mono _ Y (show (6:ℝ≥0∞) ≤ P by exact_mod_cast hP)).trans ?_
      exact (hf hν).cube hr₀ hP' hY (by omega : r ≤ 2*r)
    have he : prediction β Y n = prediction β X n :=
      prediction_resample (.of_continuous X.continuous) (by omega : r-1 < n)
    rw [← he]
    refine (hwr d Y (hs.predict hx β _) hY n hl).trans ?_
    have hw' := weight_nonneg ν b r n
    calc
      _ ≤ W * weight ν b r n * (F * high β P X r) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg hW.le hw')
      _ = W * F * weight ν b r n * high β P X r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left ..).trans (le_max_right ..)) hw') (high_nonneg ..)
  · have h₁ := hM.double b r hr
    rw [weight_self hν.free b hr] at h₁
    have h₂ : D ≤ C * weight ν b r n := by
      have hm := hM.pos
      have he := h₁.trans (mul_le_mul_of_nonneg_left (weight_anti hν.free b r hn' hl.le)
        (by positivity))
      refine (le_mul_of_one_le_right (zero_le_one.trans hD) he).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..))
        (weight_nonneg ..)
    exact (hd β ν hν hr hn X.continuous hx).trans
      (mul_le_mul h₂ (prediction_le_high β r hP' X.continuous) (Detect.prediction_nonneg ..)
        ((zero_le_one.trans hD).trans h₂))

theorem WallPower.propagate (hw : WallPower β ν b) (hν : Row β ν)
    (ha : Determinant.AxialPower β) (hP : 128 ≤ P) :
    ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ (d : Fin 3) (X : Reading),
      Signed b d X → DependsOn X (box r : Set Site) → ∀ n : ℕ, r ≤ n →
        high β P X n ≤ C * weight ν b r n * high β P X r := by
  obtain ⟨D,hD,hd⟩ := hw.first hν ha (by omega : 6 ≤ P)
  obtain ⟨M,hM⟩ := growth hν.free ha
  obtain ⟨r₀,C,hC,hc⟩ := Moment.transport P hP
    (by norm_num : (0:ℝ) ≤ 7/4) (by norm_num)
  refine ⟨C*M*D,mul_pos (mul_pos hC hM.pos) (zero_lt_one.trans_le hD),?_⟩
  filter_upwards [hd,eventually_ge_atTop r₀,eventually_gt_atTop 0] with r hr hr₀ hr' d X hs hx n hn
  let w (j : ℕ) := D * weight ν b r j * high β P X r
  have hn' := hr'.trans_le hn
  have h₁ (j : ℕ) (hj : r ≤ j) (hj' : j ≤ n) :
      (j:ℝ)^(7/4:ℝ) * w j ≤ (n:ℝ)^(7/4:ℝ) * (M * w n) := by
    apply (Transfer.rescale (hr'.trans_le hj) hn').mp
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hM.bound b r j n (hr'.trans_le hj) hj') (zero_le_one.trans hD))
      (high_nonneg β P X r)).trans_eq ?_
    unfold w
    ring
  have h₂ : high β P X r ≤ w r := by
    unfold w
    rw [weight_self hν.free b hr',mul_one]
    exact le_mul_of_one_le_left (high_nonneg ..) hD
  have h₃ := (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ (r:ℝ)^(7/4:ℝ))).trans (h₁ r le_rfl hn)
  have h₄ := hc hν r n X _ hr₀ hr' hn X.continuous hx
    ((mul_nonneg (by positivity) (high_nonneg ..)).trans h₃) h₃
    (fun j hj hj' => (mul_le_mul_of_nonneg_left (hr d X hs hx j hj)
      (by positivity)).trans (h₁ j hj hj'))
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn') (7/4:ℝ))
  exact h₄.trans_eq (by unfold w; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
