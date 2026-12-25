module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Series.Geometric
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Moment.Control
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Moment.Hard

/-! Recover the required coefficient from the pairing of bounded observables.
First choose the strength of the tests independently of the smoothing width,
then compare their readings using the mean-square replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Constant (hard soft mild leaf continuous_hard continuous_soft)
open Ratio.Far (seed seed_nonneg sum_seed)
open Duration (two unit)
open Decay.Graph.State (mass)

variable {U W : Window} {s t K R u ε : ℝ} {X : SpinConfiguration N → ℝ}
  {m w : ℕ}

/-- A smooth nonnegative cutoff of the inner magnetic window. -/
def tested (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (U W : Window)
    (R s t : ℝ) (X : SpinConfiguration N → ℝ) : ℝ :=
  weigh i j ν U W 0 (fun σ => cosine (t * R) (X σ) * damp i j U (s / R) σ)

theorem tested_error (hK : 0 ≤ K) (hR : 0 < R) (hs : 0 ≤ s) (hs1 : 2 * K * s ≤ 1 / 2)
    (hX : Continuous X) (hb : ∀ k, |weigh i j ν U W k (fun σ => cosine (t * R) (X σ))| ≤
      budget K R k) :
    |tested i j ν U W R s t X - weigh i j ν U W 0 (fun σ => cosine (t * R) (X σ))| ≤
      2 * (24 * (2 * K) ^ 4) * (2 * K * s) := by
  have h1 := damp_weigh (ν := ν) (i := i) (j := j) (U := U) (W := W)
    (X := fun σ => cosine (t * R) (X σ)) ((continuous_cosine _).comp hX) (s / R)
  have h2 := (sum_tail h1 (show 0 ≤ 24 * (2 * K) ^ 4 by positivity) (by positivity)
    hs1 fun k => damp_term hK hR hs (hb k)).2
  simpa only [tested, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] using h2

/-- The value and the quadratic approximation of the smoothed cosine. -/
theorem smoothed_error (hK : 0 < K) (hR : 0 < R) (ht : 0 < t)
    (ht1 : (6 * K * t) ^ 2 ≤ 1 / 2) (hX : Continuous X) (k : ℕ)
    (hb : ∀ l, R ^ (2 * l + 2) * |weigh i j ν U W k (fun σ => X σ ^ (2 * l + 2))| ≤
      ((2 * l + 2 + (k + 2)).factorial : ℝ) * (3 * K) ^ (2 * l + 2 + (k + 2)) * R ^ (k + 2)) :
    |weigh i j ν U W k (fun σ => cosine (t * R) (X σ))| ≤ budget (12 * K) R k ∧
      |weigh i j ν U W k (fun σ => cosine (t * R) (X σ)) -
        weigh i j ν U W k (fun σ => X σ ^ 2)| ≤ budget (12 * K) R k * (6 * K * t) ^ 2 := by
  have h1 := cosine_weigh (ν := ν) (i := i) (j := j) (U := U) (W := W) hX (mul_pos ht hR) k
  have h2 := sum_tail h1 (div_nonneg (budget_nonneg (by positivity) hR.le k) zero_le_two)
    (sq_nonneg _) ht1 (fun l => cosine_term hK hR ht (hb l))
  simpa only [coeff_zero, one_mul, mul_zero, zero_add, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using h2

/-- The response bounds needed for fixed inner and outer windows. -/
structure Bounds (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (m w : ℕ)
    (u K R : ℝ) (U W : Window) : Prop where
  core : 0 ≤ U
  outer : 0 ≤ W
  response : two i j ν U (U + W) ≤ K * R
  above : ∀ x ∈ box (2 ^ m), mass i j ν (U + W) {unit x, unit x} ≤ 8 * u
  cover : ∀ x ∈ box (2 ^ m), Control i j ν (box (2 ^ m)) (seed (2 ^ m)) (leaf m w) (R⁻¹ • U)
    (K / R) (leaf m w x)
  near : Control i j ν (box (2 ^ m)) (seed (2 ^ m)) (leaf m w) (R⁻¹ • U) (K / R) (R⁻¹ • U)
  far : Control i j ν (box (2 ^ m)) (seed (2 ^ m)) (leaf m w) (R⁻¹ • U) (K / R) (R⁻¹ • W)

/-- Use the same bounded tests for all widths. -/
theorem compare (h : BoundaryState β ν) (hij : i ≠ j) (hK : 2 ≤ K) (hε : 0 < ε) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ ∀ (m w : ℕ) (u R : ℝ) (U W : Window), 0 < u → 0 < R →
      Bounds i j ν m w u K R U W →
      |tested i j ν U W R s t (hard i j m u) - tested i j ν U W R s t (soft i j m w)| ≤ ε →
      weigh i j ν U W 0 (fun σ => soft i j m w σ ^ 2) ≤
        weigh i j ν U W 0 (fun σ => hard i j m u σ ^ 2) + 4 * ε := by
  let D := 12 * K
  have hK0 : 0 < K := by linarith
  have hD : 0 < D := by positivity
  set d := min (1 / 2) (ε / (2 * (24 * (2 * D) ^ 4))) with hd
  have hd0 : 0 < d := lt_min (by norm_num) (by positivity)
  set s := d / (2 * D) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : 2 * D * s = d := mul_div_cancel₀ _ (by positivity)
  have hs2 : 2 * D * s ≤ 1 / 2 := hs1.trans_le (min_le_left _ _)
  have hs3 : 2 * (24 * (2 * D) ^ 4) * (2 * D * s) ≤ ε := by
    rw [hs1, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  set e := min (1 / 2) (ε / (24 * D ^ 4)) with he
  have he0 : 0 < e := lt_min (by norm_num) (by positivity)
  set t := √e / (6 * K) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : (6 * K * t) ^ 2 = e := by
    rw [ht, mul_div_cancel₀ _ (by positivity), Real.sq_sqrt he0.le]
  have ht2 : (6 * K * t) ^ 2 ≤ 1 / 2 := ht1.trans_le (min_le_left _ _)
  refine ⟨s, t, hs0, ht0, fun m w u R U W hu hR hb hex => ?_⟩
  have hsoft (k : ℕ) := smoothed_error hK0 hR ht0 ht2 (continuous_soft m w) k
    (weigh_bound h hij (fun x _ => seed_nonneg _ x) (sum_seed subset_rfl) hR hb.cover hb.near hb.far k)
  have hnear := (tested_error hD.le hR hs0.le hs2 (continuous_soft m w) (fun k => (hsoft k).1)).trans hs3
  have hquad : budget D R 0 * (6 * K * t) ^ 2 ≤ ε := by
    rw [budget_zero, ht1, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hl := (hsoft 0).2.trans hquad
  have hfar := (tested_error hD.le hR hs0.le hs2 (continuous_hard m u) (t := t) fun k =>
    (hard_bound h hij hb.core hb.outer hu hK hR hb.response hb.above (mul_pos ht0 hR) k).trans
      (budget_mono hK0.le (by simp only [D]; linarith) hR.le k)).trans hs3
  have hpath := cosine_le h hij hb.core hb.outer
    (fun x => div_nonneg (seed_nonneg (2 ^ m) x) hu.le) (box (2 ^ m)) 0 (mul_pos ht0 hR)
  change |weigh i j ν U W 0 (fun σ => cosine (t * R) (hard i j m u σ))| ≤
    weigh i j ν U W 0 (fun σ => hard i j m u σ ^ 2) at hpath
  linarith [(abs_le.mp hnear).1, (abs_le.mp hex).1, (abs_le.mp hfar).2, (abs_le.mp hl).1,
    (abs_le.mp hpath).2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
