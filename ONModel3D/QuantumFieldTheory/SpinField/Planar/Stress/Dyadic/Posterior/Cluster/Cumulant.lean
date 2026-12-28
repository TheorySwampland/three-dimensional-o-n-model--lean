module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Product

/-! Stability of the second and third cumulants under total variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory

namespace Cluster

variable {E : Type} [MeasurableSpace E] {P Q : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A cumulant written on an arbitrary observation space, including a
product of independent copies. -/
def cumulant (P : Measure E) (n : ℕ) (F : Fin n → E → ℝ) : ℝ :=
  let M := fun g : E → ℝ => ∫ x, g x ∂P
  match n, F with
  | 2, F => M (F 0 * F 1) - M (F 0) * M (F 1)
  | 3, F => M (F 0 * F 1 * F 2) - M (F 0 * F 1) * M (F 2) -
      M (F 0 * F 2) * M (F 1) - M (F 1 * F 2) * M (F 0) +
        2 * M (F 0) * M (F 1) * M (F 2)
  | _, _ => 0

def cost (c B : ℝ) : ℝ :=
  let a := 1 + 2 * scoreCost c B 2
  let b := 1 + 2 * (2 * scoreCost c B 4)
  let e := 1 + 2 * (3 * scoreCost c B 6)
  (b + 2 * a ^ 2) + (e + 6 * b * a + 16 * a ^ 3)

variable {c B R : ℝ}

theorem cost_pos (hc : 0 < c) (hB : 1 ≤ B) : 0 < cost c B := by
  have h₂ := scoreCost_pos hc hB 2
  have h₄ := scoreCost_pos hc hB 4
  have h₆ := scoreCost_pos hc hB 6
  dsimp only [cost]
  positivity

theorem cumulant_gap (hc : 0 < c) (hB : 1 ≤ B) (hR : 1 ≤ R)
    {n : ℕ} {F : Fin n → E → ℝ}
    (hp : Envelope P F c B R) (hq : Envelope Q F c B R) :
    |cumulant P n F - cumulant Q n F| ≤ cost c B * R ^ 3 * Real.sqrt (tvDist P Q) := by
  have h₂ := scoreCost_pos hc hB 2
  have h₄ := scoreCost_pos hc hB 4
  have h₆ := scoreCost_pos hc hB 6
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hs := cost_pos hc hB
  have hz : |(0 : ℝ) - 0| ≤ cost c B * R ^ 3 * Real.sqrt (tvDist P Q) := by
    rw [sub_self, abs_zero]
    positivity
  have a := fun k => (hp.one k).pair (hq.one k) h₂.le hr
  have b := fun k l => (hp.two k l).pair (hq.two k l) (by positivity) (by positivity)
  have e := fun k l m => (hp.three k l m).pair (hq.three k l m) (by positivity) (by positivity)
  have ht := Pair.const (Real.sqrt_nonneg (tvDist P Q)) (show (0 : ℝ) ≤ 2 by norm_num)
  rcases n with _ | (_ | (_ | (_ | n)))
  · exact hz
  · exact hz
  · refine ((b 0 1).sub ((a 0).mul (a 1))).gap.trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    dsimp only [cost]
    refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_right₀ hR (show 2 ≤ 3 by decide)) (by positivity) (by positivity))
    exact le_of_eq (by ring)
  · have h₁ := (e 0 1 2).sub ((b 0 1).mul (a 2))
    have h₂' := h₁.sub ((b 0 2).mul (a 1))
    have h₃ := h₂'.sub ((b 1 2).mul (a 0))
    have h₄' := h₃.add (((ht.mul (a 0)).mul (a 1)).mul (a 2))
    refine h₄'.gap.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    dsimp only [cost]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (by positivity))
    exact le_of_eq (by ring)
  · exact hz

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
