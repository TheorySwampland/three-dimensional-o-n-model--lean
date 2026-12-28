module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic

/-! A contact estimate uniform in the field strength. The coefficient
and the enlarged box are fixed before sending the test spin far away. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact

open Filter
open Thermal.Ring.Patch (fixed)
open Pair (graph mass inner)

def Cost (a : ℕ) (D : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop,
    ∀ s d : ℕ, 1 ≤ s → 4096 * (L*s) ≤ d → ∀ᶠ N : ℕ in atTop,
      ∀ x : ↥(box N), ‖x.val‖ = ↑(L*s:ℕ) → ∀ t : ℝ, ∀ ht : 0 ≤ t,
      remainder (graph d N) (inner s N) (inner (4*s) N) none (some x) ht ≤
        ENNReal.ofReal (D * mass (a*s) d N * fixed (graph d N) (some x) (inner (a*s) N))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact
