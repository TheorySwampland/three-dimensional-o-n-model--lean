module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Sample

/-! A one-sided exterior comparison at unit scale. Only a
fixed bounded magnetic test on the inside is sampled. The
continuum radius may be slightly smaller than the lattice wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open scoped InnerProductSpace Topology

def Outside (r : ℝ) (Y : Test) : Prop :=
  ∀ ω η : Field 2, (∀ g : SpinTest 2,
    (∀ x, radius x ≤ r → g x = 0) → ω g = η g) → Y ω = Y η

def Cost {Q : FieldLaw 2} (v : Magnetic Q) (r B : ℝ) : Prop :=
  ∀ Y : Test, Outside r Y → 2 * ⟪v,probe Q Y⟫_ℝ - ‖probe Q Y‖^2 ≤ B

def Barrier (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest) : Prop :=
  ∀ (u : ℕ → ℕ) (hu : ∀ i, 0 < u i), Tendsto u atTop atTop →
    ∀ Q : FieldLaw 2, HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q →
    ∀ (F : Test) (b r B : ℝ), Annular b F → 0 < b → b < 1/8 → 1/8 < r → r < 1/4 →
    Cost (probe Q F) r B → ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      let Z := sample ν hS f (reciprocal (u i) (hu i)) F
      copyPair ν (width 1 (u i)) Z Z ≤ B + ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
