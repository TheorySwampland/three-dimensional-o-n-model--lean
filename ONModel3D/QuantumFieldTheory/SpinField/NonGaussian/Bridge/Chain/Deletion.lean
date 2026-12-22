module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Power
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Word

/-! For every number of confined chains the same initial deletion increases the normalized integral. A single terminal partition ratio accounts for all stays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
variable {I : Type} [DecidableEq I] {q r : I → ℝ} {a b : I} {u v : List I}
    {F H : (I → ℝ) → ℝ≥0∞}
variable {b c d : Kernel I} {M : ℝ≥0∞}

def Stays (b : Kernel I) (q : I → ℝ) := ∀ w, b w ≠ 0 → ∀ i ∈ w, q i = 1

theorem act_pair (hb : Stays b q) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hm : ∀ s : I → ℝ, 0 ≤ s → s ≤ 1 → F s ≤ H (q*s)) :
    act b F r ≤ act b H (q*r) := by
  refine tsum_le_tsum fun w => ?_
  by_cases hw : b w = 0
  · simp [hw]
  exact mul_le_mul_right (integrate_pair (hb w hw) hr hr' hm) _

variable [Countable I]

omit [Countable I] in
theorem iterate_pair (hb : Stays b q) (k : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hm : ∀ s : I → ℝ, 0 ≤ s → s ≤ 1 → F s ≤ H (q*s)) :
    iterate b k F r ≤ iterate b k H (q*r) := by
  induction k generalizing r with
  | zero => exact hm r hr hr'
  | succ k ih => exact act_pair hb hr hr' fun _ ht ht' => ih ht ht'

theorem iterate_scale (b : Kernel I) (k : ℕ) (c : ℝ≥0∞) (hF : Measurable F) (q : I → ℝ) :
    iterate b k (fun r => c * F r) q = c * iterate b k F q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [iterate,iterate,funext ih,act_scale b (measurable_iterate _ hF _)]

variable {E : Type} [Fintype I] [Fintype E] (g : Graph I E)

omit [Countable I] in
theorem deletion (hc : Stays c q) (hb : c ≤ b) (hq : 0 ≤ q) (hQ : q ≤ 1) (k : ℕ) :
    iterate c k (Z g) 1 / Z g 1 ≤ iterate b k (Z g) q / Z g q := by
  have he := iterate_pair (F := fun s => (Z g 1)⁻¹ * Z g s)
    (H := fun s => (Z g q)⁻¹ * Z g s) hc k zero_le_one le_rfl
    (fun _ hr hu => Prediction.vacuum_fraction g hq hQ hr hu)
  rw [mul_one,iterate_scale _ _ _ (measurable_Z g),iterate_scale _ _ _ (measurable_Z g)] at he
  rw [ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul]
  exact he.trans (mul_le_mul_right (iterate_mono hb k hq hQ (fun _ _ _ => le_rfl)) _)

omit [Countable I] in
theorem loss (hc : Stays c q) (hb : b = c+d) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hm : ∀ s : I → ℝ, 0 ≤ s → s ≤ 1 → act b (Z g) s ≤ M * Z g s) (k : ℕ) :
    iterate b (k+1) (Z g) 1 / Z g 1 ≤ iterate b (k+1) (Z g) q / Z g q +
      ((k:ℝ≥0∞)+1) * M^k * (act d (Z g) 1 / Z g 1) := by
  refine (ENNReal.div_le_div_right (marginal hb (measurable_Z g) hm k zero_le_one le_rfl) _).trans ?_
  rw [div_eq_mul_inv,add_mul,mul_assoc _ (act d _ 1)]
  exact add_le_add (deletion g hc (part_le hb) hq hQ _) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
