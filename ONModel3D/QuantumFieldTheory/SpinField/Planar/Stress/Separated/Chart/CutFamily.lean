module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Cut
public import MaximalCorrelation.Transfer

/-!
# Uniform disks for separated lattice cuts

At a prescribed positive gap, a common radius and bound work for every
normal, every high side and every center tuple in the compact set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)

/-- Moving the entire high side of any separated cut gives a bounded
holomorphic disk at all sufficiently small spacings. -/
def CutFamily {n : ℕ} (a : ℕ → Spacing) (F : ℕ → (Fin n → Site) → ℝ) : Prop :=
  ∀ L : Set (Config 2 n), IsCompact L → (∀ y ∈ L, Function.Injective y) →
    ∀ δ : ℝ, 0 < δ → ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∀ᶠ k in atTop, ∀ x : Fin n → Site, position (a k) ∘ x ∈ L →
        ∀ (u : Normal) (S : Finset (Fin n)),
          (∀ i ∈ S, ∀ j ∉ S, δ ≤ (a k).val * ((u.ht (x i) - u.ht (x j) : ℤ) : ℝ)) →
            CutDisk (a k) (F k) x (fun i => if i ∈ S then u.v else 0) R M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
