module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! The shell count is logarithmic. Once the transition shells are
pairwise disjoint there is a single comparison between their two radii,
independent of the number of finer scales. -/

variable {n j k : ℕ} {y : Config 2 n} {d : ℝ}

def coefficient : ℝ := 16 / Real.log 2

theorem coefficient_pos : 0 < coefficient := div_pos (by norm_num)
  (Real.log_pos (by norm_num))

private theorem not_apart (hy : Function.Injective y) (h : ¬ Apart k y) (i : Fin n) :
    (2:ℝ)^k ≤ 8 * Real.sqrt (envelope 1 i y) := by
  unfold Apart at h
  push Not at h
  obtain ⟨a,b,hab,hb⟩ := h
  have hr := Geometry.radius_pos (sub_ne_zero.mpr (hy.ne hab))
  have hd : radius (y a - y b) ≤ 8 * ((2:ℝ)^k)⁻¹ := by
    rw [dist_eq_norm, width] at hb
    exact (Scaling.Collision.Ring.radius_le_two_norm _).trans (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (envelope_edge i y hab) (by norm_num : (0:ℝ) ≤ 8))
  rw [← div_eq_mul_inv, le_div_iff₀ hr, mul_comm]
  rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hd

theorem index_le (hy : Function.Injective y) (h : ¬ Apart k y) (i : Fin n)
    (hd : 0 < d) :
    ((k+1:ℕ):ℝ) ≤ coefficient * loss i d y := by
  have hp : 0 < d * (2:ℝ)^(k+1) := by positivity
  have hl := Real.log_le_sub_one_of_pos hp
  rw [Real.log_mul hd.ne' (by positivity), Real.log_pow] at hl

  have hk := mul_le_mul_of_nonneg_left (not_apart hy h i) hd.le
  rw [pow_succ] at hl
  rw [coefficient, div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  unfold loss penalty
  linarith only [hl, hk, neg_le_abs (Real.log d), abs_nonneg (Real.log d)]

theorem choose_scale (hy : Function.Injective y) (i : Fin n) (hd : 0 < d) (k : ℕ) :
    ∃ j, j ≤ k ∧ (j = k ∨ Apart j y) ∧ (j:ℝ) ≤ coefficient * loss i d y := by
  classical
  have he : ∃ a, a = k ∨ Apart a y := ⟨k,Or.inl rfl⟩
  refine ⟨Nat.find he, Nat.find_min' he (Or.inl rfl), Nat.find_spec he, ?_⟩
  cases h : Nat.find he with
  | zero =>
    rw [Nat.cast_zero]
    exact mul_nonneg coefficient_pos.le (zero_le_one.trans (loss_one i hd y))
  | succ j =>
    have hj : ¬Apart j y := fun ha => Nat.find_min he (by omega : j < Nat.find he) (Or.inr ha)
    exact index_le hy hj i hd

private theorem increments {F : ℕ → ℝ} {A B : ℝ} (h₀ : |F 0| ≤ A)
    (h₁ : ∀ k, |F (k+1) - F k| ≤ B) (k : ℕ) :
    |F k| ≤ A + k*B := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    rw [show F (k+1) = (F (k+1) - F k) + F k by abel]
    exact (abs_add_le _ _).trans ((add_le_add (h₁ k) ih).trans_eq (by push_cast; ring))

theorem estimate {F : ℕ → ℝ} {A B C Δ : ℝ} {i : Fin n}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hy : Function.Injective y) (hd : 0 < d)
    (h₀ : |F 0| ≤ A * envelope Δ i y)
    (h₁ : ∀ k, |F (k+1) - F k| ≤ B * envelope Δ i y)
    (h₂ : ∀ j k, j ≤ k → Apart j y → |F k - F j| ≤ C * envelope Δ i y)
    (k : ℕ) :
    |F k| ≤ (A + B * coefficient + C) * major Δ i d y := by
  obtain ⟨j,hj,ha,hl⟩ := choose_scale hy i hd k
  have he := envelope_nonneg Δ i y
  have hs : |F k - F j| ≤ C * envelope Δ i y := by
    rcases ha with rfl | ha
    · rw [sub_self, abs_zero]
      exact mul_nonneg hC he
    exact h₂ j k hj ha
  have ht := coefficient_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (loss_le_major Δ i hd y)
    (by positivity : 0 ≤ A + B * coefficient + C))
  have hF := increments h₀ h₁ j
  have hx : |F k| ≤ |F k - F j| + |F j| := by
    simpa only [sub_add_cancel] using abs_add_le (F k - F j) (F j)
  have hm := mul_le_mul_of_nonneg_right (loss_one i hd y) (mul_nonneg (add_nonneg hA hC) he)
  have hn := mul_le_mul_of_nonneg_right hl (mul_nonneg hB he)
  linarith only [hs,hF,hx,hm,hn]

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
