module

public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Shell

/-! Average moving cap centers by Fubini in the ambient Euclidean volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction

open MeasureTheory Vacuum
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+} {t ε : ℝ}

open Metric Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → SpinSpace N} {z : SpinSpace N}

theorem Invariant.tube (hinv : Invariant μ F) (hF : Measurable F) (z : SpinSpace N) (t : ℝ) :
    μ {x | ‖F x - z‖ ≤ t} * volume (annulus z t) ≤
      volume (closedBall (0 : SpinSpace N) (2*t)) := by
  let S := {p : Ω × SpinSpace N | ‖F p.1 - p.2‖ ≤ 2 * t}
  have hS : MeasurableSet S :=
    measurableSet_le ((hF.comp measurable_fst).sub measurable_snd).norm measurable_const
  calc
    _ = ∫⁻ y : SpinSpace N, (annulus z t).indicator
        (fun _ => μ {x | ‖F x - z‖ ≤ t}) y := by
      rw [lintegral_indicator_const (measurable_annulus z t)]
    _ ≤ (μ.prod volume) S := by
      rw [Measure.prod_apply_symm hS]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ annulus z t
      · rw [Set.indicator_of_mem hy]
        exact hinv.enlarge hF hy
      rw [Set.indicator_of_notMem hy]
      exact bot_le
    _ = _ := by
      rw [Measure.prod_apply hS]
      have he (x : Ω) : volume (Prod.mk x ⁻¹' S) =
          volume (closedBall (0 : SpinSpace N) (2*t)) := by
        have h : Prod.mk x ⁻¹' S = closedBall (F x) (2*t) := by
          ext y
          simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, mem_closedBall, dist_eq_norm,
            norm_sub_rev y]
        rw [h, Measure.addHaar_closedBall_center]
      simp only [he, lintegral_const, measure_univ, mul_one]

theorem Invariant.radial (hinv : Invariant μ F) (hF : Measurable F) (z : SpinSpace N)
    (ht : 0 < t) :
    μ.real {x | ‖F x - z‖ ≤ t} * ((‖z‖ + t)^N.val - ‖z‖^N.val) ≤ (2*t)^N.val := by
  have hv : (0 : ℝ) < volume.real (ball (0 : SpinSpace N) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hh : μ.real {x | ‖F x - z‖ ≤ t} * volume.real (annulus z t) ≤
      volume.real (closedBall (0 : SpinSpace N) (2*t)) := by
    simpa only [Measure.real_def, ENNReal.toReal_mul] using
      ENNReal.toReal_mono measure_closedBall_lt_top.ne (hinv.tube hF z t)
  have hs : closedBall (0 : SpinSpace N) ‖z‖ ⊆ closedBall 0 (‖z‖ + t) :=
    closedBall_subset_closedBall (le_add_of_nonneg_right ht.le)
  rw [annulus, measureReal_sdiff hs measurableSet_closedBall measure_closedBall_lt_top.ne,
    Measure.addHaar_real_closedBall _ _ (by positivity),
    Measure.addHaar_real_closedBall _ _ (norm_nonneg _),
    Measure.addHaar_real_closedBall _ _ (by positivity), ← sub_mul, ← mul_assoc] at hh
  simpa only [SpinSpace, finrank_euclideanSpace, Fintype.card_fin] using
    le_of_mul_le_mul_right hh hv

theorem shell_cost (hε : 0 < ε) (z : SpinSpace N)
    (ht : 0 < t) (he : ε ≤ ‖z‖ + t) :
    ε^(N.val-1) * t ≤ (‖z‖ + t)^N.val - ‖z‖^N.val := by
  set n := N.val - 1
  have en : N.val = n + 1 := (Nat.sub_add_cancel N.pos).symm
  change ε^n * t ≤ _
  have hpw (x : ℝ) : x^N.val = x^n * x := by rw [en, pow_succ]
  rw [hpw, hpw]
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le he n) ht.le
  have hq := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_right ht.le) n) (norm_nonneg z)
  linarith only [hp,hq]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction
end
