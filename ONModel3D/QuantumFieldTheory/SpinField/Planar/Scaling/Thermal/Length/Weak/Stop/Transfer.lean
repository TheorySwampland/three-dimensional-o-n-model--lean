module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Revive

/-! The charge bound on one common stopping table controls all debits in the selected entrance sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Current.Twist.Row
open scoped ENNReal

namespace Stop

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (P : Site → I) (q q₀ : I → ℝ) (a b : I)
    (Z : Finset Site) (f : Site → ℝ) (A : Site → I → Prop) (Q : ℝ)
    (s t : ℕ) {d : (I → ℝ) → ℝ} {ε C : ℝ}

theorem draw_debit (hq : 0 ≤ q₀) (hf : ∀ z, 0 ≤ f z) (hC : 0 ≤ C)
    (hd : Continuous d) (hm : Antitone d)
    (hs : ∀ u r, 0 ≤ r → r ≤ q₀ → d (Function.update r b (q b)) ≤ ε → ∀ y,
      Jump.charge (Choose.picked Z f A Q u) f G P (box (3*s)) P (Jump.tile t)
        (fun _ => q₀) r y ≤ C * ∑ v ∈ box (3*s), response G r y (P v)) :
    Choose.draw Z f A Q G q₀ a b (Jump.debit G q b d ε P s t) ≤
      ENNReal.ofReal C * ENNReal.ofReal (∑ v ∈ box (3*s), response G q₀ a (P v)) := by
  have h : Antitone fun r => d (Function.update r b (q b)) := by
    intro r u hu
    apply hm
    intro i
    by_cases hi : i = b
    · rw [hi,Function.update_self,Function.update_self]
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]
      exact hu i
  refine bound G (box (3*s)) P Z f A Q (ε := ε) hq ENNReal.ofReal_ne_top
    (hd.comp (Choose.update_continuous q b)) h (terminal_measurable G q₀ P t)
    (terminal_anti G q₀ P t) (Jump.debit_measurable G q b hd.measurable ε P s t)
    (fun z _ y _ hr he => debit_le_flow G q₀ P s t q b d ε z y hr he) ?_ a b
  intro u r hr he hx y
  rw [flow_charge G q₀ P s t _ f hf hr he y,flow_one G _ P hr y,
    ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hs u r hr he hx y)

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
