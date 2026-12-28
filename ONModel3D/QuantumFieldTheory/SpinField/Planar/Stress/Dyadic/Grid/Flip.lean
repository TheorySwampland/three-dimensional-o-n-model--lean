module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.CubeTable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Covariance

/-! # Reflection of the marked Palm table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation Matrix

namespace Net

/-- Reverse the root offset and the entire public frame. Private labels
stay in frame coordinates. -/
def flip (H : Marks) : Public H ≃ᵐ Public H :=
  Cube.act (Equiv.refl _) (fun _ => false) H

theorem flip_preserving (H : Marks) :
    MeasurePreserving (flip H) (law H).toMeasure (law H).toMeasure :=
  Cube.preserving _ _ _

theorem frame_neg (x : Point 2) :
    turn (Cube.frame (Equiv.refl _) (fun _ => false)) x = -x := by
  ext i
  rw [Cube.coord]
  simp [direction]

theorem flip_pos (W : Window) (ν : Law) (H : Marks) (k : ℕ) (ℓ M : ℝ)
    (ω : Public H) (i : Index k M) :
    (table W ν H k ℓ M (flip H ω)).pos i = -(table W ν H k ℓ M ω).pos i :=
  frame_neg _

private theorem spin_neg (σ : SpinConfiguration 2) :
    Cube.spin (Equiv.refl _) (fun _ => false) σ = σ ∘ Neg.neg := by
  funext x
  change σ (signedPermutation _ _ x) = σ (-x)
  apply congrArg
  ext i
  simp [signedPermutation, direction]

private theorem sign_neg (b : Posterior.Axis) :
    Chain.sign (Equiv.refl _) (fun _ => false) b = Posterior.parity b := by
  have he : cubeMatrix (Equiv.refl _) (fun _ => false) = -(1 : Tensor) := by
    ext i j
    by_cases h : i = j <;> simp [cubeMatrix, direction, h]
  unfold Chain.sign Posterior.parity
  rw [he, det_neg, det_one]
  split <;> norm_num [direction]

theorem flip_matches (W : Window) (ν : Law) (H : Marks) (k : ℕ) (ℓ M : ℝ) :
    ∀ᵐ ω ∂(law H).toMeasure, Posterior.Matches (table W ν H k ℓ M (flip H ω))
      (table W ν H k ℓ M ω) (Equiv.refl _) Posterior.reflect Posterior.parity := by
  filter_upwards [Cube.offset_ae (Equiv.refl _) (fun _ => false) H] with ω hω
  have h := Cube.rotated_table (Equiv.refl _) (fun _ => false) W ν H k ℓ M ω hω
  refine Posterior.matches_reflect _ rfl (fun i => ?_) (fun i j σ => ?_) (fun i b j σ => ?_)
  · rw [flip_pos, neg_neg]
    rfl
  · rw [← spin_neg]
    exact h.signal i j σ
  · rw [← spin_neg, ← sign_neg]
    exact h.velocity i b j σ

end Net

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
