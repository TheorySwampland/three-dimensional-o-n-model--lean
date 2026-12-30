module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Blend
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert a discrete family of continuous upper bounds on rare
events to one local exponential test. Compactness lets the argument
use only finite sums, with bounds uniform in their length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Real Finset MeasureTheory
open Prior.Volume (Config integrable)

variable {μ : Measure Config} [IsProbabilityMeasure μ] {f : Config → ℝ} {n : ℕ}

/-- A continuous upper bound on the event of crossing a cubic threshold. -/
def Rare (μ : Measure Config) (f : Config → ℝ) (n : ℕ) : Prop :=
  ∃ g : Config → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧
    (∀ x, (n:ℝ)^3 < f x → 1 ≤ g x) ∧ (∫ x, g x ∂μ) ≤ exp (-8*(n:ℝ)^2)

private theorem discount (n : ℕ) :
    exp (((n:ℝ)+2)^2) * exp (-8*((n:ℝ)+1)^2) ≤ (1/2:ℝ)^n := by
  have h : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le two_pos exp_one_gt_two.le
  rw [← exp_add]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h n)
  rw [← exp_natCast_mul,exp_le_exp]
  linarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]

private theorem cost (N : ℕ) : ∑ j ∈ range N, (1/2:ℝ)^j ≤ 2 - 2*(1/2:ℝ)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,pow_succ]
    linarith

private theorem envelope (f : Config → ℝ) (g : ℕ → Config → ℝ)
    (hn : ∀ j x, 0 ≤ g j x) (hh : ∀ j x, ((j+1:ℕ):ℝ)^3 < f x → 1 ≤ g j x)
    (N : ℕ) (x : Config) (hx : f x ≤ ((N:ℝ)+1)^3) :
    meter (f x) ≤ exp 1 + ∑ j ∈ range N, exp (((j:ℝ)+2)^2) * g j x := by
  induction N with
  | zero =>
    simpa only [Nat.cast_zero,zero_add,one_pow,range_zero,sum_empty,add_zero] using
      (meter_mono hx).trans_eq (meter_cube (by positivity))
  | succ N ih =>
    rw [sum_range_succ,← add_assoc]
    rcases le_or_gt (f x) (((N:ℝ)+1)^3) with h|h
    · exact le_add_of_le_of_nonneg (ih h) (mul_nonneg (exp_pos _).le (hn ..))
    rw [Nat.cast_succ,add_assoc,one_add_one_eq_two] at hx
    have hb := hh N x (by rwa [Nat.cast_succ])
    refine (meter_mono hx).trans ((meter_cube (by positivity)).trans_le ?_)
    exact le_add_of_nonneg_of_le (add_nonneg (exp_pos _).le (sum_nonneg fun j _ =>
      mul_nonneg (exp_pos _).le (hn ..))) (le_mul_of_one_le_right (exp_pos _).le hb)

theorem meter_integral (hf : Continuous f) (h : ∀ n : ℕ, 1 ≤ n → Rare μ f n) :
    (∫ x, meter (f x) ∂μ) ≤ 5 := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt M
  have hb (x : Config) : f x ≤ ((N:ℝ)+1)^3 := by
    refine (le_abs_self _).trans ((hM x trivial).trans (hN.le.trans ?_))
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by simp) (by decide : 3 ≠ 0))
  choose g hg hn hh hi using fun j : ℕ => h (j+1) (by omega)
  have hi' (j : ℕ) (_ : j ∈ range N) : Integrable (fun x => exp (((j:ℝ)+2)^2) * g j x) μ :=
    (integrable (hg j) _).const_mul _
  refine (integral_mono (integrable (meter_continuous.comp hf) μ)
    ((integrable_const _).add (integrable_finsetSum _ hi'))
    (fun x => envelope f g hn hh N x (hb x))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi'),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ hi']
  have hc : (∑ j ∈ range N, ∫ x, exp (((j:ℝ)+2)^2) * g j x ∂μ) ≤ 2 := by
    refine le_trans ?_ ((cost N).trans (sub_le_self _ (by positivity)))
    refine sum_le_sum fun j _ => ?_
    rw [integral_const_mul]
    have he := hi j
    rw [Nat.cast_succ] at he
    exact (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans (discount j)
  linarith only [hc,exp_one_lt_three]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
