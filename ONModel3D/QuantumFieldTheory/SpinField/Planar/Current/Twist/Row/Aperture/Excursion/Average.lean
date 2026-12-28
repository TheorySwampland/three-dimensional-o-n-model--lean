module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Split

/-! Averaging the new endpoint preserves a uniform estimate for the
cost of rejoining one arm. This is the normalization used in the
single-root product estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A D : I → Prop}

variable {J : Type} (S : Finset J) (F : J → I)

def mean (j : I) (r : I → ℝ) :=
  ENNReal.ofReal ((∑ z ∈ S, response G r j (F z)) / (S.card : ℝ))

omit [DecidableEq I] in
theorem mean_eq (j : I) (r : I → ℝ) :
    mean G S F j r = ENNReal.ofReal (S.card : ℝ)⁻¹ * ∑ z ∈ S, leg G j (F z) r := by
  rw [mean,div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..)]

omit [DecidableEq I] in
theorem mean_measurable (j : I) : Measurable (mean G S F j) := by
  simp_rw [funext (mean_eq G S F j)]
  exact (Finset.measurable_sum _ fun z _ => leg_measurable G j (F z)).const_mul _

omit [DecidableEq I] in
theorem mean_mono (j : I) : Monotone (mean G S F j) := by
  intro r s hrs
  rw [mean_eq,mean_eq]
  exact mul_le_mul_right (Finset.sum_le_sum fun _ _ => leg_mono G hrs _ _) _

theorem price_mean {x : I} {C : ℝ≥0∞} (hs : S.Nonempty)
    (h : ∀ z ∈ S, enter G q x D (fun j r => leg G x a r * leg G j (F z) r) ≤ C) :
    price G q x a D (mean G S F) ≤ C := by
  let L (z : J) (j : I) (r : I → ℝ) := leg G x a r * leg G j (F z) r
  have hm (z : J) (j : I) : Measurable (L z j) :=
    (leg_measurable G x a).mul (leg_measurable G j _)
  have hL (j : I) (r : I → ℝ) : leg G x a r * mean G S F j r =
      ENNReal.ofReal (S.card : ℝ)⁻¹ * ∑ z ∈ S, L z j r := by
    rw [mean_eq,mul_left_comm,Finset.mul_sum]
  unfold price
  simp_rw [hL]
  rw [enter_mul G _ (F := fun j r => ∑ z ∈ S, L z j r)
    (fun j => Finset.measurable_sum _ fun z _ => hm z j),enter_sum G S hm]
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul S _ _ h) _).trans_eq ?_
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
