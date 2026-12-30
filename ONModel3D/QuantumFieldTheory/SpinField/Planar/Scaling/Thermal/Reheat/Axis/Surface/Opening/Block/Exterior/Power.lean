module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import MaximalCorrelation.LongScale

/-! The same square-root power works at all temperatures in
the band. An update of the starting cube supplies a continuous
input to the transfer theorem without changing the later mirrors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior

open Critical Stress.Fixed MeasureTheory ProbabilityTheory Filter
open Stress.Fixed.Construction.Displacement (InBox inBox_bounded)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 long_equal_radius)
open Detect.Displacement.Report (prediction_of_bound support estimate)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s : ℕ} {X : Observable}

theorem mirror_le (hν : Detect.Row β ν) (hX : InBox ν r X)
    (hx : (∫ σ, X σ ∂ν.toMeasure) = 0) (hs : 0 < s) :
    Real.sqrt s * Shell.mirror ν X s ≤
      Real.sqrt (150 * (1 + (r:ℝ))) * Real.sqrt (variance X ν.toMeasure) := by
  have hμ := hν.reflected
  have hl : IsLocalL2 ν.toMeasure (Metric.closedBall 0 r) X :=
    hX.mono fun _ hu => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact mem_box_norm.mp hu
  have hp := (Normal.axis 2).mirror_preserving hμ (2*s)
  have hd : 0 < dist 0 ((Normal.axis 2).mirror (2*s) 0) := by
    rw [Recovery.Smooth.Exterior.image_distance]
    positivity
  have hc := long_equal_radius.image_le hμ hp ((Normal.axis 2).mirror_isometry _) hd hl
  rw [covariance_eq_sub hX.memLp (hX.pullback hp).memLp, hx, zero_mul, sub_zero,
    Recovery.Smooth.Exterior.image_distance,Normal.axis_mirror] at hc
  simp only [Pi.mul_apply] at hc
  rw [Shell.mirror, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) (Nat.cast_nonneg s)).trans_eq ?_
  have : (0:ℝ) < s := by positivity
  field_simp
  ring

set_option maxHeartbeats 550000 in
theorem power :
    ∃ C > (0:ℝ), ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Detect.Row β ν →
      ∀ r s : ℕ, 1 ≤ r → 2*r ≤ s → ∀ X : Observable, IsBoundedObservable X →
      DependsOn X (box r : Set Site) → (∫ σ, X σ ∂ν.toMeasure) = 0 →
      ∀ M : ℝ, (∀ σ, |X σ| ≤ M) →
        Detect.prediction β X s ≤ C * Real.sqrt ((r:ℝ) / s) * M := by
  obtain ⟨C,hC,h⟩ := Detect.transfer Current.bounded_twist (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨22*C+2,by positivity,fun β ν hν r s hr hs X hX hx hx₀ M hM => ?_⟩
  have h₀ : 0 ≤ M := (abs_nonneg _).trans (hM (Stress.Fixed.exterior 0))
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs₀ := Real.sqrt_pos.mpr hs'
  rw [Real.sqrt_div (Nat.cast_nonneg _),← mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀' hs₀]
  have hd : Real.sqrt (r+1:ℕ) ≤ 2*Real.sqrt r := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    linarith
  by_cases hL : 2*(r+1) ≤ s
  · have hu : Real.sqrt (150 * (1 + (r:ℝ))) ≤ 20 * Real.sqrt r := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith only [hr']
    have hv : Real.sqrt (variance X ν.toMeasure) ≤ M := by
      refine Real.sqrt_le_iff.mpr ⟨h₀,?_⟩
      exact (variance_le_sq_of_bounded (.of_forall fun σ => abs_le.mp (hM σ))
        hX.1.aemeasurable).trans_eq (by ring)
    let Y := Detect.gibbsAverage β (box r) X
    have hs' : DependsOn X (box (r+1) : Set Site) := dependsOn_box_mono (Nat.le_succ r) hx
    have hy : DependsOn Y (box (r+1) : Set Site) := by
      have hz := Detect.wall_dependsOn (β := β) (r := r+1) (by omega) hX.1 hs'
      exact hz.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
    have hY : IsBoundedObservable Y := Detect.bounded_update (β := β) hX (box r)
    have hYb (σ) : |Y σ| ≤ M := by
      simpa only [Detect.Displacement.Report.wall,Nat.add_sub_cancel] using
        Detect.Displacement.Report.estimate (β := β) (r+1) hM σ
    have hp : Detect.prediction β Y (r+1) ≤ M :=
      prediction_of_bound (β := β) (r := r+1) (by omega) hY hYb
    have hh := h β ν hν (r+1) s Y (20*Real.sqrt r*M) (Nat.succ_pos r) hL
      (Detect.continuous_gibbsAverage (β := β) hX hx) hy (by positivity) (fun k hk _ => by
        rw [← Real.sqrt_eq_rpow,show Shell.mirror ν Y k = Shell.mirror ν X k from
          Detect.mirror_resample hν (by omega : r < k) hX hx]
        exact (mirror_le hν (inBox_bounded ν hX hx) hx₀ (by omega : 0 < k)).trans
          (mul_le_mul hu hv (Real.sqrt_nonneg _) (by positivity)))
    have he : Detect.prediction β Y s = Detect.prediction β X s :=
      Detect.prediction_resample (β := β) hX (by omega : r < s)
    rw [he,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hh
    refine hh.trans ?_
    have hb := mul_le_mul hd hp (Detect.prediction_nonneg (β := β) _ _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hb hC.le,mul_nonneg (Real.sqrt_nonneg (r:ℝ)) h₀]
  have hw : Real.sqrt s ≤ 2*Real.sqrt r := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hl : s ≤ 4*r := by omega
    norm_num
    exact_mod_cast hl
  refine (mul_le_mul hw (prediction_of_bound (β := β) (by omega : 0 < s) hX hM)
    (Detect.prediction_nonneg (β := β) _ _) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (Real.sqrt_nonneg _)) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior
