module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Budget
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The square estimate gives only a square root of the number of
graphs in a first moment. Consequently the exponential expansion
is absolutely summable at every finite source strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

def ways (n : ℕ) := (√(n : ℝ))^n

theorem ways_pos (n : ℕ) : 0 < ways n := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h, ways]
  unfold ways
  positivity

theorem ways_square (n : ℕ) : ways n ^ 2 = (n : ℝ)^n := by
  rw [ways, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem ways_series (x : ℝ) : Summable (fun n => x^n * ways n / n.factorial) := by
  refine Summable.of_norm_bounded_eventually (summable_geometric_of_abs_lt_one
    (by norm_num : |(1/2 : ℝ)| < 1)) ?_
  rw [Nat.cofinite_eq_atTop]
  have hh := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually_ge_atTop (2 * |x| * exp 1), eventually_gt_atTop 0] with n hn hp
  have ht : 0 < √(n : ℝ) := by positivity
  have hu : |x| / √n * exp 1 ≤ 1/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    change 2 * |x| * exp 1 ≤ √(n : ℝ) at hn
    linarith only [hn]
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, abs_mul, abs_pow, abs_of_pos (ways_pos _)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu n)
  rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (n : ℝ)
    (Nat.cast_nonneg n) n) (by positivity))
  rw [← ways_square, div_pow]
  have hv := ways_pos n
  change _ ≤ |x|^n / ways n * (ways n ^ 2 / n.factorial)
  field_simp
  exact le_rfl

def mass (R : ℝ) := (box R).real univ

theorem volume_mass (R : ℝ) (n : ℕ) : (volumeBox R n).real univ = mass R ^ n := by
  rw [Measure.real, volumeBox, Measure.pi_univ]
  simp [mass, Measure.real]

variable {β R B : ℝ} {a b : Point 2} {n : ℕ} {F : Config 2 n → ℝ}

theorem Bound.absolute (h : Bound β R B a b F) (hb : 0 ≤ β) (hh : β < 3/4)
    (hB : 0 < B) (hm : AEStronglyMeasurable F (volumeBox R n)) :
    (∫ x, |F x| ∂volumeBox R n) ≤ B * ways n * (mass R ^ n + rate β R ^ n) := by
  obtain ⟨hs, hi, ha⟩ := h.integral hb hh hB.le hm
  let A := B * ways n
  have hp : 0 < A := mul_pos hB (ways_pos _)
  have ht : (∫ x, |F x| ∂volumeBox R n) ≤ ∫ x, A + (F x)^2 / A ∂volumeBox R n := by
    refine integral_mono hi.abs ((integrable_const _).add (hs.div_const _)) fun x => ?_
    rw [← sub_le_iff_le_add', le_div_iff₀ hp]
    nlinarith only [sq_nonneg (|F x| - A), sq_abs (F x), sq_nonneg A, sq_nonneg (F x)]
  refine ht.trans ?_
  rw [integral_add (integrable_const _) (hs.div_const _), integral_const, smul_eq_mul,
    integral_div, volume_mass, mul_add, mul_comm A]
  rw [← ways_square] at ha
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right ha hp.le).trans_eq ?_)
  unfold A
  have := ways_pos n
  field_simp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
