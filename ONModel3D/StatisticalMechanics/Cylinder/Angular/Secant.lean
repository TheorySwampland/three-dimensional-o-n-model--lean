module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Definition

/-! Positive transfer moments remain convex after exponential tilting.
The secant inequality compares two arbitrary positive integer times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

def weight (q a : ℝ) := Real.exp (-(q/2) * a)

def shift (m n : ℕ) := 2 - (n:ℝ)/m

theorem shift_pos (hj : j ≤ m) (hm : 0 < m) : 0 < shift m j := by
  have h : (j:ℝ)/m ≤ 1 := (div_le_one (by positivity : 0 < (m:ℝ))).mpr (by exact_mod_cast hj)
  unfold shift
  linarith

theorem secant {a : ℕ → ℝ} (ha : ∀ n, 2 * a (n+1) ≤ a n + a (n+2))
    (hj : 0 < j) (hjm : j ≤ m) :
    (m:ℝ)/j * a j - ((m:ℝ)/j - 1) * a 0 ≤ a m := by
  have hi : Monotone (fun n => a (n+1) - a n) := monotone_nat_of_le_succ fun n => by
    linarith only [ha n]
  have hs (n : ℕ) (hn : j ≤ n) : a j - a 0 ≤ j * (a (n+1) - a n) := by
    rw [← Finset.sum_range_sub a j]
    refine (Finset.sum_le_sum (s := Finset.range j)
      (g := fun _ => a (n+1)-a n) (fun i h => hi ((Finset.mem_range.mp h).le.trans hn))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht : m * (a j - a 0) ≤ (j:ℝ) * (a m - a 0) := by
    induction m, hjm using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hs n hn]
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  field_simp
  linarith only [ht]

theorem weight_identity (m n : ℕ) (a : ℝ) :
    weight (shift m (n+1)) a ^ 2 = weight (shift m n) a * weight (shift m (n+2)) a := by
  unfold weight shift
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  push_cast
  ring

theorem convex_weight (hβ : 0 ≤ β) (f : C(Layer N L,ℝ)) (m : ℕ) (a : ℝ) :
    ∀ n, 2 * (weight (shift m (n+1)) a * Stationary.moment β f (n+1)) ≤
      weight (shift m n) a * Stationary.moment β f n +
      weight (shift m (n+2)) a * Stationary.moment β f (n+2) := by
  let F (n : ℕ) := weight (shift m n) a * Stationary.moment β f n
  have hn (n) : 0 ≤ F n := mul_nonneg (Real.exp_pos _).le (Stationary.moment_nonneg hβ f n)
  intro n
  have h : F (n+1)^2 ≤ F n * F (n+2) := by
    unfold F
    rw [mul_pow, mul_mul_mul_comm (weight (shift m n) a), ← weight_identity]
    exact mul_le_mul_of_nonneg_left (Stationary.moment_logconvex hβ f n) (sq_nonneg _)
  change 2 * F (n+1) ≤ F n + F (n+2)
  apply le_of_sq_le_sq _ (add_nonneg (hn n) (hn (n+2)))
  linarith only [h, sq_nonneg (F n - F (n+2))]

theorem jensen (hβ : 0 ≤ β) (f g : C(Layer N L,ℝ))
    (hj : 0 < j) (hjm : j ≤ m) (a : ℝ) :
    (m:ℝ)/j * (weight (shift m j) a * (Stationary.moment β f j + Stationary.moment β g j)) -
      ((m:ℝ)/j - 1) * (weight 2 a * (Stationary.moment β f 0 + Stationary.moment β g 0)) ≤
    weight 1 a * (Stationary.moment β f m + Stationary.moment β g m) := by
  have hm := hj.trans_le hjm
  have h₀ : shift m 0 = 2 := by simp [shift]
  have h₁ : shift m m = 1 := by
    rw [shift,div_self (by positivity : (m:ℝ) ≠ 0)]
    norm_num
  have h (F : C(Layer N L,ℝ)) := secant (a := fun n => weight (shift m n) a *
    Stationary.moment β F n) (convex_weight hβ F m a) hj hjm
  simp only [h₀,h₁] at h
  linarith only [h f,h g]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
