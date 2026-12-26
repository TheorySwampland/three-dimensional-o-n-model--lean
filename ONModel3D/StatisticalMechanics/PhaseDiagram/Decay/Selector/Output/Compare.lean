module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Shift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Visit

/-! The three terms of the squared replacement error as functions of the
displacement. Positivity bounds the smoothed fourth moment by the two
ordinary contractions. The mixed term uses the sharp three-point profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Backward.Double (band Setting)
open Far.Constant (leaf leaf_le leaf_nonneg)
open Duration (windowed two unit)
open Ratio (relative_pos)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {n k w : ℕ} {ε : ℝ}

/-- The mixed moment at displacement `x`. -/
def cross (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n w : ℕ) (x : Site) : ℝ :=
  4 ^ n * windowed i j ν {unit 0, unit 0} {leaf n w x, leaf n w x} / relative i j ν n

/-- The second moment after smoothing both labels. -/
def fourth (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n w : ℕ) (x : Site) : ℝ :=
  4 ^ n * windowed i j ν {leaf n w 0, leaf n w 0} {leaf n w x, leaf n w x}

/-- The expression to average, with the two mixed terms combined by symmetry. -/
def residual (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n w : ℕ)
    (x : Site) : ℝ := second i j ν n x - 2 * cross i j ν n w x + fourth i j ν n w x

theorem cross_nonneg (h : BoundaryState β ν) (hij : i ≠ j) (n w : ℕ) (x : Site) :
    0 ≤ cross i j ν n w x := by
  refine div_nonneg (mul_nonneg (by positivity) (Duration.windowed_nonneg h hij ?_ ?_))
    (relative_pos h hij n).le
  · simp [Duration.unit_nonneg]
  · simp [leaf_nonneg]

theorem fourth_le (h : BoundaryState β ν) (hij : i ≠ j) (n w : ℕ) (x : Site) :
    fourth i j ν n w x ≤ 2 * both i j ν n w x ^ 2 := by
  have h1 := Product.positive hij h (leaf n w 0) (leaf n w x) (leaf_nonneg _ _ _)
  rw [Ratio.defect] at h1
  rw [fourth, both, mul_pow, ← four_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem residual_near (h : BoundaryState β ν) (hij : i ≠ j) (n w : ℕ) (x : Site) :
    max 0 (residual i j ν n w x) ≤ second i j ν n x + 2 * both i j ν n w x ^ 2 := by
  refine max_le (add_nonneg (second_nonneg h hij _ _) (by positivity)) ?_
  exact add_le_add (sub_le_self _ (mul_nonneg two_pos.le (cross_nonneg h hij _ _ _)))
    (fourth_le h hij _ _ _)

theorem cross_close (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν)
    (hu : Steady i j ν) (hm : Smooth i j ν) (hw : 2 ^ (k + 1) ≤ w) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ band k n, |cross i j ν n w x - 2 * one i j ν n w x ^ 2| ≤ ε := by
  have hw1 : 1 ≤ w := Nat.one_le_two_pow.trans hw
  filter_upwards [Backward.Double.sharp h hij hs hu hm (k + 1)
    (show 0 ≤ 512 * (w : ℝ) ^ 3 by positivity) hε, dyadic.eventually (eventually_ge_atTop w)]
    with n hn hn' x hx
  let f := leaf n w x
  have hsub : ((2 : ℝ) ^ n • f).support ⊆ band (k + 1) n :=
    Finsupp.support_smul.trans (leaf_band hw hx)
  have hb (y) : |((2 : ℝ) ^ n • f) y| ≤ 512 * (w : ℝ) ^ 3 / 4 ^ n := by
    rw [Finsupp.smul_apply, smul_eq_mul, abs_of_nonneg (mul_nonneg (by positivity)
      (leaf_nonneg n w x y))]
    refine (mul_le_mul_of_nonneg_left (leaf_le hw1 hn' x y) (by positivity)).trans_eq ?_
    rw [show (8 : ℝ) ^ n = 2 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
    field_simp
  have h1 := hn _ _ hsub hsub hb hb
  have h2 := Duration.windowed_smul (i := i) (j := j) (ν := ν) {unit 0, unit 0} 0 ((2 : ℝ) ^ n)
    {f, f}
  have h3 : ({f, f} : Multiset Duration.Window).map ((2 : ℝ) ^ n • ·) =
      {(2 : ℝ) ^ n • f, (2 : ℝ) ^ n • f} := by simp
  rw [h3, add_zero, add_zero, Multiset.card_pair, ← four_pow] at h2
  rw [h2, Ratio.two_smul_right] at h1
  have hr := relative_pos h hij n
  unfold cross one
  rw [div_sub' hr.ne', abs_div, abs_of_pos hr, div_le_iff₀ hr]
  convert h1 using 2
  unfold f
  ring

theorem residual_far (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν)
    (hf : Chain.IsFree i j ν) (hu : Steady i j ν) (hm : Smooth i j ν) (k : ℕ) (hε : 0 < ε) :
    ∃ W : ℕ, ∀ w ≥ W, ∀ᶠ n in atTop, ∀ x ∈ band k n,
      max 0 (residual i j ν n w x) ≤ error i j ν n x + 8 * ε := by
  obtain ⟨W, hW⟩ := squares h hij hs hf hu k hε
  refine ⟨max W (2 ^ (k + 1)), fun w hw => ?_⟩
  obtain ⟨hw1, hw2⟩ := max_le_iff.mp hw
  filter_upwards [hW w hw1, cross_close h hij hs hu hm hw2 hε] with n hn hc x hx
  refine max_le (add_nonneg (abs_nonneg _) (by positivity)) ?_
  have h1 := (abs_le.mp (hn x hx).1).1
  have h2 := (abs_le.mp (hn x hx).2).2
  have h3 := (abs_le.mp (hc x hx)).1
  rw [residual, error]
  linarith [fourth_le h hij n w x, le_abs_self (second i j ν n x - 2 * single i j ν n x ^ 2)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
