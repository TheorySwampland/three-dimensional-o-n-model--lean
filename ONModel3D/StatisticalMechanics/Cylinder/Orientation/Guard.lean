module

public import ONModel3D.StatisticalMechanics.Cylinder.Orientation.Continuity
public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Guard
import Mathlib.Tactic

/-! Uniform comparison of the moving frame with the limiting test on
compact sets of raw observations. The same continuous envelope controls
the tails before and after passage to the limiting probability measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation

open Filter MeasureTheory
open Mehler (Label)
open Reading (Full Pair)
open Observe (cap)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {m : ℝ} {S : Finset Label}

theorem guard (hm : 0 < m) (f : Full N S →ᵇ ℝ) (k : ℕ) :
    ∀ᶠ p in 𝓝 (center N m), ∀ z,
      ‖f (orient m p z) - test hm f z‖ ≤
        cap (add_nonneg (norm_nonneg f) (norm_nonneg f)) k z := by
  let B := ‖f‖ + ‖f‖
  let K := Metric.closedBall (0 : Full N S) (B * (k+1 : ℝ))
  have hk : IsCompact K := isCompact_closedBall _ _
  have he : ∀ᶠ p : Pair N × Full N S in 𝓝 (center N m) ×ˢ 𝓝ˢ K,
      ‖f (orient m p.1 p.2) - test hm f p.2‖ < 1 / (k+1 : ℝ) := by
    refine hk.mem_prod_nhdsSet_of_forall fun z _ => ?_
    have hz : Tendsto (fun p : Pair N × Full N S => f (orient m p.1 p.2))
        (𝓝 (center N m) ×ˢ 𝓝 z) (𝓝 (test hm f z)) :=
      (f.continuous.tendsto _).comp (orient_limit hm tendsto_fst tendsto_snd)
    have h := (hz.sub (((test hm f).continuous.tendsto z).comp tendsto_snd)).norm
    simp only [sub_self,norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [he.curry] with p hp z
  have hb : ‖f (orient m p z) - test hm f z‖ ≤ B :=
    (norm_sub_le ..).trans (add_le_add (f.norm_coe_le_norm _)
      (f.norm_coe_le_norm (orient m (center N m) z)))
  refine le_min hb ?_
  by_cases hz : z ∈ K
  · exact (le_of_lt (subset_of_mem_nhdsSet hp hz)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg z)) (by positivity))
  · simp only [K,Metric.mem_closedBall,dist_zero_right,not_le] at hz
    exact hb.trans ((le_div_iff₀ (by positivity)).mpr
      (hz.le.trans (le_add_of_nonneg_right zero_le_one)))

theorem close (hm : 0 < m) (A : ℝ) (f : Full N S →ᵇ ℝ) (k : ℕ) :
    ∃ ε > (0:ℝ), ∀ (L : ℕ+) (p : Layer N L × Layer N L),
      dist (means p) (center N m) < ε →
      ‖Gauge.test (fun q => f (Reading.Z S A q)) p - test hm f (Temporal.raw S m A p)‖ ≤
        cap (add_nonneg (norm_nonneg f) (norm_nonneg f)) k (Temporal.raw S m A p) := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp ((near N hm).and (guard hm f k))
  refine ⟨ε,hε,fun L p hp => ?_⟩
  have h' := h (Metric.mem_ball.mpr hp)
  rw [test_eq hm A _ p h'.1.1 h'.1.2]
  exact h'.2 _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation
end
