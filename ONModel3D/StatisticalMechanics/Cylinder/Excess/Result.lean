module

public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Jump
import Mathlib.Tactic

/-! The two-volume comparison supplies the pressure input to the face-diagonal heat trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess

open Filter MeasureTheory
open scoped Topology

variable {N L R : ℕ+} {β ρ m δ ε : ℝ}

theorem input (hβ : 0 ≤ β) (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1/4)
    (he : Shape.Estimate N β ρ m 1 (lower δ) (upper δ))
    (h : High N β ρ m (fun L => upper δ L / 4))
    (h' : High N β ρ m (fun L => upper δ L / 2)) :
    Skew.Input N β (bulk N β) :=
  input_of_jump hβ (jump_limit hρ hm hδ hd he h h')

theorem heat (hβ : 0 ≤ β) (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1/4)
    (he : Shape.Estimate N β ρ m 1 (lower δ) (upper δ))
    (h : High N β ρ m (fun L => upper δ L / 4))
    (h' : High N β ρ m (fun L => upper δ L / 2))
    {c : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in Shape.widths, ∀ p : ℕ, c * L.val ≤ p → p ≤ L.val →
      Cyclic.heat N L β p ≤ Real.exp (ε * L.val) *
        Spectral.partition N L β L.val ^ ((2 * (p : ℝ)) / L.val) :=
  Skew.bound hβ (input hβ hρ hm hδ hd he h h') hc hε

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess
end
