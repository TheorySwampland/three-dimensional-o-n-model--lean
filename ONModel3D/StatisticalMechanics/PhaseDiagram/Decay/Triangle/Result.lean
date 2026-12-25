module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Flux
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Log
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Sector
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Size
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Half
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Visit

/-! One summable sequence of costs pays for the single steps, for the ordinary two-point
function and for the defect of every interval of scales, non-gaussianity/summable/triangle.md,
(1). The inputs are the seam of net charge two and the Hilbert–Schmidt bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open Finset MeasureTheory
open Duration (Window two)
open Ratio (IsSource IsCost Transfer Single Hilbert defect wave)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem spread_half (h : Threshold.BoundaryState β ν) : SpreadHalf ν := fun κ => by
  obtain ⟨C, hC, hs⟩ := Ratio.Trace.Shift.spread_half (Growth.reflected h).1 κ
  refine ⟨C, hC, fun D r h1 h2 h3 => ?_⟩
  obtain ⟨w, hw, hh, hU⟩ := hs D r h1 h2 h3 0 false
  exact ⟨w, hw, hh, fun U S hc hd hS => hU U S hc hd hS⟩

theorem two_le (hij : i ≠ j) : 2 ≤ N.val := by
  have h1 := i.isLt
  have h2 := j.isLt
  have h3 := Fin.val_ne_of_ne hij
  omega

/-- The defect of one step, arrival/side.md, (5). -/
theorem step_defect (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hS : PairSeam i j ν) :
    OneStep i j ν :=
  one_step h (two_le hij) hij (Product.positive hij h)
    (sided h hij hS (mixed h (two_le hij) hij smooth (spread_half h)))

theorem cost_summable (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (s : ℕ) :
    Summable (cost i j ν s) := by
  refine Summable.add ?_ ((summable_nat_add_iff s).mpr (Fourth.summable_deficit h hij))
  refine (summable_nat_add_iff s).mp ?_
  simpa only [Nat.add_sub_cancel] using Energy.summable_energy h i j

/-- The costs of the scales. -/
theorem exists_cost (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hS : PairSeam i j ν) :
    ∃ μ e : ℕ → ℝ, IsCost i j ν μ e ∧ Transfer i j ν e ∧ Single i j ν μ ∧ ∀ l, 0 < μ l := by
  obtain ⟨e, he, hse, ht⟩ := Energy.exists_transfer h hij
  obtain ⟨ha, hn⟩ := Energy.flux_charge h hij
  obtain ⟨C, s, hC, hs⟩ := step_defect h hij hS
  set F := Radial.flux (charge i j 1 ν)
  have hF (l : ℕ) : 0 ≤ F l - F (l + 1) := sub_nonneg.mpr (ha (Nat.le_succ l))
  have hc (l : ℕ) : 0 < cost i j ν s l := Sector.cost_pos h hij s l
  let μ (l : ℕ) := e l + e (l + 1) + (F l - F (l + 1)) + cost i j ν s l
  have hμ (l : ℕ) : 0 < μ l :=
    add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (he l) (he (l + 1))) (hF l)) (hc l)
  have hcμ (l : ℕ) : cost i j ν s l ≤ μ l :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg (he l) (he (l + 1))) (hF l))
  have hFs : Summable fun l => F l - F (l + 1) := by
    refine summable_of_sum_range_le (c := F 0) hF fun n => ?_
    rw [sum_range_sub']
    exact sub_le_self _ (hn n)
  have hcost : IsCost i j ν μ e := by
    refine ⟨he, fun l => ?_, fun l => ?_, fun l => ?_, ha,
      ((hse.add ((summable_nat_add_iff 1).mpr hse)).add hFs).add (cost_summable h hij s)⟩
    all_goals
      have h1 := he l
      have h2 := he (l + 1)
      have h3 := hF l
      have h4 := (hc l).le
      change _ ≤ e l + e (l + 1) + (F l - F (l + 1)) + cost i j ν s l
      linarith
  obtain ⟨l₀, _, hl₀⟩ := exists_min_image (range 9) μ ⟨0, by simp⟩
  obtain ⟨C', hC', hf⟩ := flux_interval h hij hcost ht (hμ l₀) fun l hl => hl₀ l (mem_range.mpr hl)
  refine ⟨μ, e, hcost, ht, ⟨C + C', by positivity, fun p a hp => ⟨fun l hl => ?_, fun b hb => ?_⟩⟩, hμ⟩
  · refine (hs l p (hp.mono (Nat.div_le_div_right (Nat.pow_le_pow_right two_pos hl)))).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right hC') (hcμ l) (hc l).le (by positivity)
  · refine (hf p a b hp hb).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) ?_)
    exact sum_nonneg fun l _ => (hμ l).le

/-- The defect of an interval of scales, triangle.md, (1), with the logarithm of its length
and of its inverse cost. -/
theorem interval_defect (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hS : PairSeam i j ν)
    (hh : Hilbert i j ν) :
    ∃ μ : ℕ → ℝ, (∀ l, 0 < μ l) ∧ Summable μ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (p : Window) (a b : ℕ), IsSource p (2 ^ a / 1000) → a < b →
        defect i j ν p (wave b - wave a) (wave b - wave a) +
            two i j ν p (wave b - wave a) ^ 2 ≤
          C * (∑ l ∈ Ico a b, μ l) *
            Real.log (2 + (b - a : ℕ) + 1 / ∑ l ∈ Ico a b, μ l) := by
  obtain ⟨μ, e, hc, ht, hs, hμ⟩ := exists_cost h hij hS
  exact ⟨μ, hμ, hc.summable, triangle (Growth.reflected h).1 (Product.positive hij h) hc ht hs hh
    (Ratio.moderate h (two_le hij) hij) hμ⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
