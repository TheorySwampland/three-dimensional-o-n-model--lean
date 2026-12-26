module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Definition

/-! The pair estimate has only one bare link. The rough estimate
may depend on the time of the transfer. The separated estimate
depends on the original macroscopic window and the triple cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Projection (Reading probeSites)
open NonGaussian.Harmonic.Spatial (point)

def PairBound (W : Peak.Windows) (n : ℕ) (G : Site → Site → ℝ) (F : Reading) (C : ℝ) :=
  ∀ i ∈ probeSites W n, ∀ j ∈ probeSites W n, pair (G i j) F i j ≤ C * (G i j + 1)

def TripleBound (W : Peak.Windows) (n : ℕ) (F : Reading) (η C : ℝ) :=
  ∀ a ∈ far W n η, triple F a.1 a.2.1 a.2.2 ≤ C

def Control (W : Peak.Windows) (n : ℕ) (G : Site → Site → ℝ) (F : Reading) (η C L : ℝ) :=
  PairBound W n G F C ∧ TripleBound W n F η L

def Small (W : Peak.Windows) (n : ℕ) (G : Site → Site → ℝ) (F : Reading) (η K ε : ℝ) :=
  price W n G η K F ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
end
