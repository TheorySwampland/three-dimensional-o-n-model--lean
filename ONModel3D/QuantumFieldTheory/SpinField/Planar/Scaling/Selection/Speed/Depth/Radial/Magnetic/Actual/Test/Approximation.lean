module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Approximation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! The common cylinder norm pays for the approximation of every
report with a polynomial spatial weight, independently of its law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test

open Reference Meet Meet.Reading Finset

def cost (a : ℕ) := ∑' n : ℕ, (1 + (n : ℝ)) ^ a / weight n

theorem cost_nonneg (a : ℕ) : 0 ≤ cost a :=
  tsum_nonneg fun n => div_nonneg (by positivity) (weight_pos n).le

theorem summable (a : ℕ) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ a / weight n) := by
  obtain ⟨C,_,h⟩ := price_weight (fun _ => a) 2
  refine Summable.of_nonneg_of_le
    (fun n => div_nonneg (by positivity) (weight_pos n).le) ?_
    (summable_geometric_two.mul_left C)
  intro n
  have hn := h n
  rw [Chain.Scale.Report.weight,price,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hn
  rw [weight,div_mul_eq_div_div,div_pow,one_pow,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hn) (by positivity)

theorem sum_le (a N : ℕ) :
    ∑ n ∈ range N, (1 + (n : ℝ)) ^ a / weight n ≤ cost a :=
  (summable a).sum_le_tsum _ (fun n _ => div_nonneg (by positivity) (weight_pos n).le)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] {q : Letters A}

theorem approximation (hp : ∀ S x, 0 < entries q S x) (a : ℕ) :
    (sample q hp).Approximation cubes (fun n => (1 + (n : ℝ)) ^ a) (cost a) := by
  intro f N
  refine ⟨fun n => restrict n f,le_trans ?_
    (mul_le_mul_of_nonneg_right (sum_le a N) (norm_nonneg f))⟩
  rw [sum_mul]
  refine sum_le_sum fun n _ => ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((embed_bound hp _).trans (tail n f)) (by positivity)

theorem control (hp : ∀ S x, 0 < entries q S x) (p : Letters A) (d : ℕ → ℕ) :
    ((sample q hp).tower p cubes).Control (Chain.Scale.Report.weight d 2) (cost (d 2)) :=
  (sample q hp).control p (Chain.Scale.Report.weight_one d 2)
    (cost_nonneg _) (approximation hp _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test
end
