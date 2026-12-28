module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Variation

/-! Reduce the pair of local even estimates for every moment to the
first square-root moment and first moments of long differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics Plan.Scale

variable {ν : State} {α C : ℝ}

/-- The position average and the passage back to the central pattern
require only first moments in the original lattice. -/
theorem estimates_of_first (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hs : ∃ β K : ℝ, 2 < β ∧ β < 3 ∧ 1 ≤ K ∧ SquareFirst β K)
    (hl : ∀ b : ℕ, ∃ M : ℝ, 0 ≤ M ∧ Long ν b M)
    (p : ℕ) (hp : Even p) (hp' : p ≠ 0) :
    ∃ A B : ℝ, Collar.Estimates ν p A B := by
  obtain ⟨β,K,hβ,hβ',hK,hf⟩ := hs
  obtain ⟨M,hm,h₀⟩ := hl 0
  obtain ⟨N,hn,h₁⟩ := hl (4 * p)
  have hpi := Nat.one_le_iff_ne_zero.mpr hp'
  obtain ⟨A,ha,hA⟩ := square_averaged a.free ht hβ hβ' hK hf hp hp'
  obtain ⟨B,hb,hB⟩ := amplitude_averaged a ht hm h₀ (even_two_mul p) (by omega)
  obtain ⟨U,hu,hU⟩ := square_center a.free hβ hβ' hpi ha hA (fun b _ => hl b)
  obtain ⟨V,hv,hV⟩ := variation_center a hpi hb hn hB h₁
  exact ⟨_, _, estimates a.free hp hp' (zero_le_one.trans hu) (zero_le_one.trans hv) hU hV⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
