module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Interior

/-! The remaining two-label condition uses the actual graph,
the clock of a physical entrance and the original stopping budget.
Both labels are tested only on the remote set. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Arrival (place)
open Weak (ghost erase target level)
open Weak.Choose (At)
open Weak.Lower (portion)
open Current.Twist.Row.Jump (tile full threshold observed TwoLabel)
open NonGaussian.Bridge (response)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ}

def Labels (G : NonGaussian.Bridge.Graph I E) (π : ↥(box N) → I) (S : Finset I)
    (β ξ H : ℝ) (s t l L B : ℕ) : Prop :=
  ∀ w p, Frame G π S p w (l*s) → ∀ q : I → ℝ, 0 ≤ q → q ≤ 1 →
    Linear.Clear (q ∘ π) w (l*s) →
    let P := π ∘ place N w
    full G q P β s →
    ∀ h : ℝ, ∀ hh : 0 ≤ h, ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ f : ℝ,
    0 < f → f ≤ level β s * Real.sqrt u →
    let Q := Source.table q u
    let W := ghost G S hh
    (∀ i, p i ∈ box (3*s) → response W Q (some i) none ≤ f) →
    ∀ z ∈ box (2*s), ∀ y r, At W (erase*Q) none (target p z (L*t)) (some y) r →
      observed G S hh P Q s (Function.update r none (Q none)) ≤
        threshold β (portion B) s t →
      TwoLabel W r (some ∘ P) (some y) (tile t z) β ξ H z s L t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
