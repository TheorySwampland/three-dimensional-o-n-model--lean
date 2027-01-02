module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Scalar
import Mathlib.Tactic.Ring

/-! The two pressures stay outside the mixed difference. The sum over the split of the switched sites costs a binomial factor, with no factorial depending on the size of the domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch

open Finset
open scoped Classical

variable {V X : Finset Site} {f g : Finset Site → ℝ} {p q a b : ℝ}

theorem product_bound (hx : X ⊆ V)
    (hf : ∀ Y ⊆ X, |difference f (V \ X) Y / p| ≤ 2^X.card * a^Y.card)
    (hg : ∀ Z ⊆ X, |difference g (V \ Z) Z / q| ≤ b^Z.card) :
    |difference (fun U => f U * g U) (V \ X) X / (p*q)| ≤
      (2*(a+b))^X.card := by
  rw [leibniz_at f g hx,sum_div]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ Y ∈ X.powerset, (2^X.card * a^Y.card) * b^(X \ Y).card := by
      refine sum_le_sum fun Y hY => ?_
      rw [← div_mul_div_comm,abs_mul]
      have h₁ := hf Y (mem_powerset.mp hY)
      have h₂ := hg (X \ Y) sdiff_subset
      exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
    _ = _ := by
      rw [mul_pow,show (a+b)^X.card = ∏ _ ∈ X, (a+b) from (prod_const ..).symm,
        prod_add (fun _ => a) (fun _ => b) X,mul_sum]
      exact sum_congr rfl fun _ _ => by rw [prod_const,prod_const,mul_assoc]

def determinant (f f₀ g g₀ : Finset Site → ℝ) (U : Finset Site) :=
  f U * g₀ U - f₀ U * g U

theorem determinant_bound {f₀ g₀ : Finset Site → ℝ} (hx : X ⊆ V)
    (hf : ∀ Y ⊆ X, |difference f (V \ X) Y / p| ≤ 2^X.card * a^Y.card)
    (hf₀ : ∀ Y ⊆ X, |difference f₀ (V \ X) Y / p| ≤ 2^X.card * a^Y.card)
    (hg : ∀ Z ⊆ X, |difference g (V \ Z) Z / q| ≤ b^Z.card)
    (hg₀ : ∀ Z ⊆ X, |difference g₀ (V \ Z) Z / q| ≤ b^Z.card) :
    |difference (determinant f f₀ g g₀) (V \ X) X / (p*q)| ≤
      2*(2*(a+b))^X.card := by
  have he : difference (determinant f f₀ g g₀) (V \ X) X =
      difference (fun U => f U * g₀ U) (V \ X) X -
      difference (fun U => f₀ U * g U) (V \ X) X := by
    simp only [difference,determinant,mul_sub,sum_sub_distrib]
  rw [he,sub_div,two_mul]
  exact (abs_sub ..).trans (add_le_add (product_bound hx hf hg₀) (product_bound hx hf₀ hg))

theorem determinant_value {f₀ g₀ : Finset Site → ℝ} (hf : f₀ V ≠ 0) (hg : g₀ V ≠ 0) :
    determinant f f₀ g g₀ V / (f₀ V*g₀ V) = f V / f₀ V - g V / g₀ V := by
  rw [determinant,div_sub_div _ _ hf hg,mul_comm (f₀ V)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
