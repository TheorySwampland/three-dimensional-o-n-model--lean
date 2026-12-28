module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Energy band estimates for analytic words

Fractional powers turn the Gevrey factorial into an ordinary
factorial. Summing the exponential series then bounds each matrix
block. The remaining polynomial cost can be absorbed by decreasing
the exponential weight of the input vector by a small amount.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Decay

open Real Filter
open scoped Topology

variable {a C D σ ρ s t h x y : ℝ}

private theorem scale_pow (hx : 0 ≤ x) (n : ℕ) (ρ : ℝ) : (x^n)^ρ = (x^ρ)^n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

/-- Sum all the integration by parts estimates before taking the
last power. This avoids choosing an integer cutoff for the order. -/
theorem exponential (hσ : 0 < σ) (hC : 0 < C) (hx : 0 ≤ x) (hy : 0 ≤ y) (hD : 0 ≤ D)
    (he : ∀ k : ℕ, y * x^k ≤ D * C^k * (k.factorial : ℝ)^σ) :
    y ≤ 2^σ * D * exp (-(σ / (2 * C^σ⁻¹)) * x^σ⁻¹) := by
  let u := x^σ⁻¹ / (2 * C^σ⁻¹)
  have hu : HasSum (fun k : ℕ => u^k / (k.factorial : ℝ)) (exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have ht : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1) using 1
    norm_num
  have hh : y^σ⁻¹ * exp u ≤ D^σ⁻¹ * 2 := by
    refine hasSum_le (fun k => ?_) (hu.mul_left _) (ht.mul_left _)
    have hk := Real.rpow_le_rpow (by positivity) (he k) (by positivity : 0 ≤ σ⁻¹)
    rw [Real.mul_rpow hy (pow_nonneg hx _),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hD (by positivity),
      Real.rpow_rpow_inv (by positivity) hσ.ne', scale_pow hx, scale_pow hC.le] at hk
    have hfac := Nat.factorial_pos k
    unfold u
    rw [div_pow, div_pow, one_pow, mul_pow]
    field_simp
    rw [one_div, mul_comm _ (D^σ⁻¹), ← mul_assoc]
    exact hk
  have h := Real.rpow_le_rpow (by positivity) hh hσ.le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow hy hσ.ne',
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow hD hσ.ne',
    ← Real.exp_mul] at h
  rw [show -(σ / (2 * C^σ⁻¹)) * x^σ⁻¹ = -(u*σ) by unfold u; ring,
    Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm (2^σ)]
  exact h

def level (ρ : ℝ) (n : ℕ) := (n:ℝ)^ρ

def kernel (a ρ : ℝ) (n : ℕ) := exp (-a * level ρ n)

theorem summable (ha : 0 < a) (hr : 0 < ρ) : Summable (kernel a ρ) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2/ρ) a ha).comp
    ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop)
  refine (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).of_norm_bounded_eventually_nat ?_
  filter_upwards [ht.eventually_le_const zero_lt_one, eventually_gt_atTop (0:ℕ)] with n hn hp
  change ((n:ℝ)^ρ)^(2/ρ) * kernel a ρ n ≤ 1 at hn
  rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hr.ne', Real.rpow_two] at hn
  rw [kernel, Real.norm_of_nonneg (Real.exp_pos _).le, le_div_iff₀ (by positivity), mul_comm]
  exact hn

def mass (a ρ : ℝ) := max 1 (2 * ∑' n, kernel a ρ n)

theorem mass_one (a ρ : ℝ) : 1 ≤ mass a ρ := le_max_left _ _

theorem row (ha : 0 < a) (hr : 0 < ρ) (m : ℕ) (I : Finset ℕ) :
    ∑ n ∈ I, kernel a ρ (Nat.dist m n) ≤ mass a ρ := by
  have h (T : Finset ℕ) (ht : Set.InjOn (Nat.dist m) T) :
      ∑ n ∈ T, kernel a ρ (Nat.dist m n) ≤ ∑' n, kernel a ρ n := by
    rw [← Finset.sum_image ht]
    exact (summable ha hr).sum_le_tsum _ (fun _ _ => (exp_pos _).le)
  refine le_trans ?_ (le_max_right _ _)
  rw [← Finset.sum_filter_add_sum_filter_not I (fun n => n < m), two_mul]
  refine add_le_add (h _ ?_) (h _ ?_) <;> intro u hu v hv he <;>
    simp only [Finset.mem_coe, Finset.mem_filter] at hu hv <;> unfold Nat.dist at he <;> omega

theorem norm_row {E : Type*} [NormedAddCommGroup E] {u : ℕ → E} {v : E}
    (ha : 0 < a) (hr : 0 < ρ) (m : ℕ) (hC : 0 ≤ C) (hu : HasSum u v)
    (h : ∀ n, ‖u n‖ ≤ C * kernel a ρ (Nat.dist m n)) :
    ‖v‖ ≤ C * mass a ρ := by
  refine le_of_tendsto' hu.tendsto_sum_nat.norm fun n => ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => h k)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (row ha hr m _) hC

theorem level_nonneg (ρ : ℝ) (n : ℕ) : 0 ≤ level ρ n := by unfold level; positivity

private theorem shift (hr : 0 < ρ) (hr' : ρ ≤ 1) (m n : ℕ) :
    level ρ m ≤ level ρ n + level ρ (Nat.dist m n) := by
  have h : (m : ℝ) ≤ n + (Nat.dist m n : ℝ) := by exact_mod_cast Nat.dist_tri_right' m n
  exact (Real.rpow_le_rpow (by positivity) h hr.le).trans
    (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hr.le hr')

private theorem absorb (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hh : 0 < h) (he : x ≤ 2 * y) : x^s ≤ (2/h)^s * exp (h*y) := by
  have ht : x ≤ (2/h) * exp (h*y) := by
    have h₁ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (h*y))
    refine he.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ 2/h by positivity)))
    field_simp
  refine (Real.rpow_le_rpow hx ht hs).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right
    (mul_nonneg hh.le hy) hs')) (by positivity)

/-- A loss of weight `h` absorbs the power of the band numbers.
The exponent of `h⁻¹` is strictly below one in the application. -/
theorem transfer (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 < h) (hh' : h ≤ a)
    (ht : 0 ≤ t) (ht' : t ≤ 2*a) (m n : ℕ) :
    exp (t * level ρ m) * (1 + (m:ℝ) + n)^(ρ*s) *
        exp (-(4*a) * level ρ (Nat.dist m n)) ≤
      (2/h)^s * exp a * exp ((t+h) * level ρ n) * kernel a ρ (Nat.dist m n) := by
  let δ := level ρ (Nat.dist m n)
  let z := 1 + level ρ n + δ
  have hn := level_nonneg ρ n
  have hd : 0 ≤ δ := level_nonneg _ _
  have hm : level ρ m ≤ level ρ n + δ := shift hr hr' m n
  have hb : (1 + (m:ℝ) + n)^ρ ≤ 2*z := by
    refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hr.le hr').trans ?_
    have h₀ := Real.rpow_add_le_add_rpow (a := 1) (b := (m:ℝ)) zero_le_one
      (by positivity) hr.le hr'
    rw [Real.one_rpow] at h₀
    change (1+(m:ℝ))^ρ ≤ 1 + level ρ m at h₀
    change (1+(m:ℝ))^ρ + level ρ n ≤ 2*z
    unfold z
    linarith
  rw [Real.rpow_mul (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (absorb (by positivity) (by unfold z; positivity) hs hs' hh hb) (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add, mul_assoc, mul_assoc,
    kernel, ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  change t * level ρ m + h * z + -(4*a) * δ ≤ a + ((t+h) * level ρ n + -a * δ)
  unfold z
  linarith [mul_le_mul_of_nonneg_left hm ht,
    mul_le_mul_of_nonneg_right ht' hd, mul_le_mul_of_nonneg_right hh' hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Decay
end
