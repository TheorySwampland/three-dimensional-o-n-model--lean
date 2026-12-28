module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Slack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Admission

/-! At a new entrance transfer the terminal cost of the new
windows out of the remaining bridge budget. Once the clock exceeds
its threshold, neither current nor future windows may be charged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Stop

variable {I E D α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (T : Finset D) (P : D → I)
    (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)
    (C : ℝ≥0∞) (d : (I → ℝ) → ℝ) (ε : ℝ)

def balance (Φ : α → (I → ℝ) → ℝ≥0∞) (u : List I) :=
  slack G T P C d ε (value (Choose.picked Z f A Q u) f Φ)

variable {C d ε} {q : I → ℝ} {Φ : α → (I → ℝ) → ℝ≥0∞}
    {U : α → I → (I → ℝ) → ℝ≥0∞}

theorem balance_step (hC : C ≠ ⊤) (hd : Continuous d) (hm : Antitone d)
    (hf : ∀ z, Measurable (Φ z)) (ha : ∀ z, Antitone (Φ z))
    (hu : ∀ z ∈ Z, ∀ y r, 0 ≤ r → r ≤ q →
      U z y r ≤ if d r ≤ ε then flow G T P (Φ z) y r else 0)
    (hs : ∀ u r, 0 ≤ r → r ≤ q → d r ≤ ε → ∀ y,
      flow G T P (value (Choose.picked Z f A Q u) f Φ) y r ≤ C * flow G T P 1 y r)
    (u : List I) (y : I) (r : I → ℝ) (hr : 0 ≤ r) (hR : r ≤ q) :
    due Z f A Q U u y r + nextStep G y r (balance G T P Z f A Q C d ε Φ (u ++ [y])) ≤
      balance G T P Z f A Q C d ε Φ u y r := by
  let B (w : List I) := Choose.picked Z f A Q w
  let N := born Z f A Q u y
  have h (w : List I) :
      nextStep G y r (balance G T P Z f A Q C d ε Φ w) ≤
        balance G T P Z f A Q C d ε Φ w y r :=
    slack_next G T P hC hr (measurable_value _ _ hf) (value_anti _ _ ha) hd hm
      (fun s h₁ h₂ he => hs w s h₁ (h₂.trans hR) he) y
  refine (add_le_add le_rfl (h _)).trans ?_
  by_cases he : d r ≤ ε
  · have hcost : due Z f A Q U u y r ≤ flow G T P (value N f Φ) y r := by
      unfold value
      rw [flow_sum G T P r N (fun z => ENNReal.ofReal (f z)) hf]
      refine Finset.sum_le_sum fun z hz => mul_le_mul_right ?_ _
      exact (hu z (born_sub Z f A Q u y hz) y r hr hR).trans_eq (ite_eq_left he)
    have hfin : C * flow G T P 1 y r ≠ ⊤ := by
      rw [flow_one G T P hr]
      exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
    have hj : flow G T P (value (B u) f Φ) y r + flow G T P (value N f Φ) y r =
        flow G T P (value (B (u ++ [y])) f Φ) y r := by
      unfold B N
      rw [value_union,flow_add G T P r (measurable_value _ _ hf) (measurable_value _ _ hf)]
    refine (add_le_add hcost le_rfl).trans ?_
    conv_rhs => rw [balance,slack,ite_eq_left he]
    apply ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top hfin (hs u r hr hR he y))
    rw [← add_assoc]
    exact (congrArg (· + balance G T P Z f A Q C d ε Φ (u ++ [y]) y r) hj).le.trans
      (slack_add G T P he y (hs _ r hr hR he y)).le
  · have hz : due Z f A Q U u y r = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have h' := hu z (born_sub Z f A Q u y hz) y r hr hR
      rw [ite_eq_right he] at h'
      rw [le_antisymm h' zero_le,mul_zero]
    simp only [hz,balance,slack,ite_eq_right he,zero_add,le_refl]

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
