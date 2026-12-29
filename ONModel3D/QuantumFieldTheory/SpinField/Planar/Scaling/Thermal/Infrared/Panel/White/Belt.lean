module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Chain
import Mathlib.Tactic.Linarith

/-! Evenly spaced radii in the central three quarters of a gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Scaling.Equator.Window

namespace Belt

variable {r k j : ℕ} {a : ℕ → ℝ}

theorem «exists» (g : Ramp.Gap 0 r ∅) (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    (hgap : 2*(k:ℝ)*δ ≤ g.width) :
    ∃ a : ℕ → ℝ, a 0 = g.low ∧ a k = g.high ∧ Monotone a ∧
      ∀ j < k, δ ≤ a (j+1) - a j := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let d := (g.high - g.low) / k
  have hd : δ ≤ d := by
    apply (le_div_iff₀ hk').mpr
    unfold Ramp.Gap.high Ramp.Gap.low
    linarith only [hgap,g.width_pos,show g.width = g.b - g.a from rfl]
  refine ⟨fun j => g.low + d*j,by simp,?_,?_,?_⟩
  · simp only [d,div_mul_cancel₀ _ hk'.ne',add_comm g.low,sub_add_cancel]
  · exact fun _ _ hj => add_le_add_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (hδ.le.trans hd)) _
  · intro j _
    simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    linarith only [hd]

end Belt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
