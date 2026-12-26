module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage.Multiplicity
import Mathlib.Tactic

/-! Total cost attached to the original sites or to the centers.
Both estimates have the same constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage

open MeasureTheory Four.Stream Finset
open Leaf (Side)

private theorem constants {A C a b d T : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hT : 0 ≤ T) :
    2^18 * A * C * (144*T) + d * (b⁻¹ * (2^26 * A * C^2 * a)) ≤
      2^29 * A * (C*T + d*C^2*a/b) := by
  have h₁ := zero_lt_one.trans_le hA
  have h₂ := zero_lt_one.trans_le hC
  rw [div_eq_mul_inv]
  linarith only [show 0 ≤ A*C*T by positivity, show 0 ≤ A*d*C^2*a*b⁻¹ by positivity]

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (u : E → ℝ)
    {ν : Measure (Snapshot N V E)} [IsProbabilityMeasure ν] {a b s A C : ℝ}

def contribution (s b C a : ℝ) (p : Bool) (x : Snapshot N V E) :=
  ∑ i, payment G u s b C a (Spot.atSide G p i) x

theorem integral_contribution (h : Spot.Compares G u s (1/(2*b)) C A ν) (hA : 1 ≤ A)
    (hd : Fill.Degree G) (ha : 0 < a) (hah : a ≤ Spot.size C)
    (hC : 1 ≤ C) (hb : 0 < b) (hs : 0 < s)
    (hi : Integrable (fun x => ∑ i, Count.tail G u s (1/(2*b)/48) x i) ν) (p : Bool) :
    Integrable (contribution G u s b C a p) ν ∧
    (∫ x, contribution G u s b C a p x ∂ν) ≤ (2:ℝ)^29 * A *
      (C * (∫ x, ∑ i, Count.tail G u s (1/(2*b)/48) x i ∂ν) +
        Fintype.card (Side E) * C^2 * a / b) := by
  have he (i : Side E) := integral_payment G u h hA ha hah hC hb hs (Spot.atSide G p i)
    (integrable_relaxed G u hd hs hi _)
  refine ⟨integrable_finsetSum _ fun i _ => (he i).1,?_⟩
  unfold contribution
  rw [integral_finsetSum _ (fun i _ => (he i).1)]
  refine (sum_le_sum fun i _ => (he i).2).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have h₁ := zero_lt_one.trans_le hA
  have h₂ := zero_lt_one.trans_le hC
  refine (add_le_add (mul_le_mul_of_nonneg_left (integral_blocks G u hd hs hi p)
    (show 0 ≤ (2:ℝ)^18*A*C by positivity)) le_rfl).trans ?_
  exact constants hA hC ha hb (Nat.cast_nonneg _) (integral_nonneg fun x =>
    sum_nonneg fun i _ => Count.nonneg_tail G u hs _ x i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage
end
