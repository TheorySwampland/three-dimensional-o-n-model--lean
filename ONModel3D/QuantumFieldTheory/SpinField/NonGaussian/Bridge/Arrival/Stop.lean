module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Suffix
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Terminal

/-! A first arrival may be terminated immediately at uniform cost.
The cost is independent of the length of the prefix and of all
holding times already read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory
open scoped ENNReal

variable {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site)

local notation "g" => freeGraph hβ Λ

theorem ordinary_zero_step {q : ↥Λ → ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (j : ↥Λ) (hj : q j = 1) :
    ENNReal.ofReal (Real.exp (-(6*β))) ≤ ordinary g q j j [j] := by
  rw [ordinary,finish_nil,ite_eq_left ⟨rfl,rfl⟩,run_nil,terminal,
    hold_real _ (continuous_vacuum _) _ (show 0 ≤ (initial q) 0 from h0)
      (fun _ _ _ => (vacuum_pos _ _).le)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (vacuum_pos g q)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (free_zero_step hβ Λ h0 h1 j hj)

theorem terminate (a j : ↥Λ) (u : List ↥Λ) (hj : j ∉ u) :
    ENNReal.ofReal (Real.exp (-(6*β))) * arrival g 1 a j u (fun _ => 1) ≤
      ordinary g 1 a j (u ++ [j]) := by
  rw [ordinary_split,← arrival_const_mul g _ _ _ _ _ measurable_const]
  refine arrival_mono g zero_le_one fun t ht ht' hu => ?_
  rw [mul_one]
  exact ordinary_zero_step hβ Λ ht ht' j (hu j hj)

theorem replace_suffix (a b j : ↥Λ) (u : List ↥Λ) (hj : j ∉ u) :
    ENNReal.ofReal (Real.exp (-(6*β))) * (∑' v, ordinary g 1 a b (u ++ j :: v)) ≤
      ENNReal.ofReal (response g 1 j b) * ordinary g 1 a j (u ++ [j]) := by
  refine le_trans (mul_le_mul_right (arrival_le g zero_le_one a b j u) _) ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (terminate hβ Λ a j u hj) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
