module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the mixed inequalities over two finite even Taylor polynomials. Their error is bounded independently of the truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical Collision Filter MeasureTheory Finset
open scoped Topology

def term (n : ℕ) (x : ℝ) := x^(2*n) / (2*n).factorial

def partialSum (N : ℕ) (x : ℝ) := ∑ n ∈ range N, term n x

theorem partial_tendsto (x : ℝ) : Tendsto (fun n => partialSum n x) atTop (𝓝 (Real.cosh x)) :=
  (Real.hasSum_cosh x).tendsto_sum_nat

theorem partial_bounds (N : ℕ) (x : ℝ) :
    0 ≤ partialSum N x ∧ partialSum N x ≤ Real.cosh x := by
  have hn (n : ℕ) : 0 ≤ term n x := by
    rw [term,pow_mul]
    exact div_nonneg (pow_nonneg (sq_nonneg _) _) (by positivity)
  exact ⟨sum_nonneg fun i _ => hn i,sum_le_hasSum _ (fun i _ => hn i) (Real.hasSum_cosh x)⟩

private theorem multiply (N : ℕ) (a b : ℕ → ℝ) :
    (∑ i ∈ range N, a i) * (∑ j ∈ range N, b j) =
      ∑ i ∈ range N, ∑ j ∈ range N, a i * b j := by
  rw [sum_mul]
  simp only [mul_sum]

variable {Q : FieldLaw 2} (hr : FirstZero.RegularLaw Q) (f g : RealTest)
    {A D : ℝ} (h : Bounds (data Q (tests f g)) A D)
include hr

private theorem integrable_term (n : ℕ) :
    Integrable (fun w => term n (component f w)) Q.toMeasure := by
  have hi := (mixed hr f f (2*n) 0).1
  simp only [pow_zero,mul_one] at hi
  exact hi.div_const _

private theorem integrable_pair (n m : ℕ) :
    Integrable (fun w => term n (component f w) * term m (component g w)) Q.toMeasure := by
  simp only [term,div_mul_div_comm]
  exact (mixed hr f g (2*n) (2*m)).1.div_const _

include h in
private theorem pair_term (n m : ℕ) :
    (∫ w, term n (component f w) * term m (component g w) ∂Q.toMeasure) ≤
      (∫ w, term n (component f w) ∂Q.toMeasure) * (∫ w, term m (component g w) ∂Q.toMeasure) +
        price A n * price A m * D^2 := by
  simp only [term,div_mul_div_comm,integral_div]
  have hm := moment_bound hr f g h n m
  have hp : 0 ≤ (2*n).factorial * ((2*m).factorial:ℝ) := by positivity
  refine (div_le_div_of_nonneg_right hm hp).trans ?_
  rw [add_div,mul_div_right_comm (cost A n m) (D^2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (cost_div (zero_le_one.trans h.unit) n m)
    (sq_nonneg _))

theorem integrable_partial (N : ℕ) :
    Integrable (fun w => partialSum N (component f w)) Q.toMeasure :=
  integrable_finsetSum _ fun i _ => integrable_term hr f i

theorem integrable_product (N : ℕ) :
    Integrable (fun w => partialSum N (component f w) * partialSum N (component g w)) Q.toMeasure := by
  simp only [partialSum,multiply]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_pair hr f g i j

include h in
theorem series (N : ℕ) :
    (∫ w, partialSum N (component f w) * partialSum N (component g w) ∂Q.toMeasure) ≤
      (∫ w, partialSum N (component f w) ∂Q.toMeasure) *
      (∫ w, partialSum N (component g w) ∂Q.toMeasure) + Real.exp (4*A)^2 * D^2 := by
  have hA := zero_le_one.trans h.unit
  have hp (n : ℕ) := price_nonneg hA n
  have hs : ∑ i ∈ range N, price A i ≤ Real.exp (4*A) :=
    sum_le_hasSum _ (fun i _ => hp i) (price_sum A)
  have h₀ : 0 ≤ ∑ i ∈ range N, price A i := sum_nonneg fun i _ => hp _
  have hi (i : ℕ) : Integrable
      (fun w => ∑ j ∈ range N, term i (component f w) * term j (component g w)) Q.toMeasure :=
    integrable_finsetSum _ fun j _ => integrable_pair hr f g i j
  unfold partialSum
  simp only [multiply]
  rw [integral_finsetSum _ (fun i _ => hi i),
    integral_finsetSum _ (fun i _ => integrable_term hr f i),
    integral_finsetSum _ (fun i _ => integrable_term hr g i)]
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hs 2) (sq_nonneg D)))
  rw [sq (∑ i ∈ range N, price A i),multiply,multiply]
  simp only [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_pair hr f g i j)]
  exact sum_le_sum fun j _ => pair_term hr f g h i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
