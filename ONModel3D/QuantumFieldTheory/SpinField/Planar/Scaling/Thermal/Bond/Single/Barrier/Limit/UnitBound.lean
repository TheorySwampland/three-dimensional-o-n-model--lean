module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

/-! The exterior comparison restricted to tests in the unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit

open Critical Filter
open scoped Topology

def UnitBound (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest) : Prop :=
  ∀ (u : ℕ → ℕ) (hu : ∀ i, 0 < u i), Tendsto u atTop atTop →
    ∀ Q : FieldLaw 2, HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q →
    ∀ (F : Bond.Test) (b r B : ℝ), ‖F‖ ≤ 1 → Annular b F → 0 < b → b < 1/8 →
    1/8 < r → r < 1/4 → Cost (probe Q F) r B → ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      let Z := sample ν hS f (reciprocal (u i) (hu i)) F
      copyPair ν (width 1 (u i)) Z Z ≤ B + ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit
end
