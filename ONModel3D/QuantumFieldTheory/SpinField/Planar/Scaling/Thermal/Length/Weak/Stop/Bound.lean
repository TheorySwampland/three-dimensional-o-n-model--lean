module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Balance

/-! The common-stop inequality. A uniform bound at every possible
stopping table also controls the sum of separately tested first
approaches. All terminal tests may be measured from the initial graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Stop

variable {I E D α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (T : Finset D) (P : D → I)
    (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)
    {C : ℝ≥0∞} {d : (I → ℝ) → ℝ} {ε : ℝ} {q : I → ℝ}
    {Φ : α → (I → ℝ) → ℝ≥0∞} {U : α → I → (I → ℝ) → ℝ≥0∞}

theorem bound (hq : 0 ≤ q) (hC : C ≠ ⊤) (hd : Continuous d) (hm : Antitone d)
    (hf : ∀ z, Measurable (Φ z)) (ha : ∀ z, Antitone (Φ z))
    (hv : ∀ z y, Measurable (U z y))
    (hu : ∀ z ∈ Z, ∀ y r, 0 ≤ r → r ≤ q →
      U z y r ≤ if d r ≤ ε then flow G T P (Φ z) y r else 0)
    (hs : ∀ u r, 0 ≤ r → r ≤ q → d r ≤ ε → ∀ y,
      flow G T P (value (Choose.picked Z f A Q u) f Φ) y r ≤ C * flow G T P 1 y r)
    (a b : I) :
    Choose.draw Z f A Q G q a b U ≤ C * ENNReal.ofReal (∑ v ∈ T, response G q a (P v)) := by
  refine (draw_le_tree Z f A Q G q a b hv).trans ?_
  have he (u : List I) (j : I) : Measurable (balance G T P Z f A Q C d ε Φ u j) :=
    measurable_slack G T P hd.measurable (measurable_value _ _ hf) j
  refine (telescope G a hq _ _ (measurable_due Z f A Q hv) he
    (balance_step G T P Z f A Q hC hd hm hf ha hu hs)).trans ?_
  rw [← flow_one G T P hq]
  unfold balance slack
  split
  · exact tsub_le_self
  · exact zero_le

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
