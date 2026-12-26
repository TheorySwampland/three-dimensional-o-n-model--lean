module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Definition

/-! The single surviving leg can move arbitrarily inside a bounded
neighbourhood of the origin. The remote cluster is fixed while the
lattice is refined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Cloud (Stage cluster points atom coeff)
open NonGaussian.Harmonic.Spatial (point)
open QFTInfra.Foundation
open Collision.Ring (factor)
open List (replicate)

def Moving (p : Stage → Site) :=
  ∀ᶠ a in (cluster : Filter Stage), ‖point a.2 (p a)‖ ≤ 1

def joined (ν : State) (z : UnitFn) (Δ : ℝ) (j : ℕ) (R : ℝ) (p : Stage → Site) :=
  coeff ν z (fun a => atom (p a) :: points (replicate j tip) a)
    (points (replicate (j+1) (remote R))) / factor Δ R ^ (j+1)

def trial (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (R : ℝ)
    (p : Stage → Site) (a : Stage) :=
  Odd.averageSingle Ring.Stack.empty ν z a.2 Δ (R/2)
    (points (replicate k tip) a) (points (replicate (k+1) (remote R)) a) (p a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
end
