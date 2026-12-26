module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Unique

/-! Spatial estimates for ordinary magnetic labels with the given
full-mesh unit. No bound on the lattice charge-two normalization is
assumed. All physical positions are separated for a fixed reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Filter NonGaussian Harmonic QFTInfra.Foundation
open Harmonic.Spatial
open scoped Topology

variable {ι : Type} [Fintype ι]

def Simple (q : ι → Label) : Prop := ∀ i, q i = .plus ∨ q i = .minus

def value (ν : State) (t : ℝ) (q : ι → Label) (x : ι → Site) : ℝ :=
  t ^ Fintype.card ι * Harmonic.kernel ν 0 q x

def read (ν : State) (z : UnitFn) (q : ι → Label) (k : ℕ) (x : ι → Site) : ℝ :=
  value ν (z (Harmonic.Magnetic.mesh k)).val q x

/-- The geometric part of the separated-position argument needs only
a comparison for translating the lower group across a gap. -/
def Motion (F : ℕ → (ι → Site) → ℝ) : Prop :=
  ∀ {α : Type*} {f : Filter α} {v : α → ℕ}, Tendsto v f atTop →
    ∀ {X : ι → Point 2}, Function.Injective X →
    ∀ {p : Projection} {P : ι → Prop} [DecidablePred P] {u : ℝ}, Cuts p P u X 0 →
      ∃ K : ℝ, 0 < K ∧ ∀ x : α → ι → Site, Lift f v x X →
        ∀ᶠ a in f, ∀ m : ℕ,
          |F (v a) (x a) - F (v a) (Word.splitSites p.n P (-(m:ℤ)) (x a))| ≤
            K * ((m:ℝ)/2^(v a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
end
