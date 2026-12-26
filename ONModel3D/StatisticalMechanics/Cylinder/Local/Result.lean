module

public import ONModel3D.StatisticalMechanics.Cylinder.Local.Comparison
public import ONModel3D.StatisticalMechanics.Cylinder.Model.Result

/-! From the local affinity law to the comparison of stabilizer
character integrals on every fixed transverse ball. This estimate
has no cutoff on the internal type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Local

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open Model (K)
open scoped InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {β ρ ε δ : ℝ}

theorem transfer (hβ : 0 ≤ β) (hρ : 0 < ρ) (hr : 0 < r)
    (hi : Input N β ρ r) {M : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ L in Shape.widths, ∀ a : Rotor.Field N, ‖a‖ ≤ M →
      ∀ (d : ℕ+) (R : Action N d), IsType R → ∀ y : Square L,
        ‖K R (Rotor.turn L a) 1 (test β r (Rotor.turn L a) y) -
          factor ρ r a * Model.G R r y a‖ < ε :=
  of_smoothing hβ hρ hr hi hM hε (Regularize.partition N hr (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Local
end
