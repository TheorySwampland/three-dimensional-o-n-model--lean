module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Omit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates.Algebra

/-! A multiplier independent of one slot belongs to the algebra
containing the cuts on all the other sides. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory

variable {I C X : Type*} [Fintype I] [MeasurableSpace C] [MeasurableSpace X]
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : Chart I C X} {Ω : H} {j : E →ₗᵢ[ℂ] H}

namespace Coordinates

variable [CompleteSpace H] [Nonempty X] [DecidableEq I] [Nontrivial I]
    (e : Coordinates q Ω j)

theorem exterior (i : I) (D : VonNeumannAlgebra H)
    (h : ∀ k, k ≠ i → ∀ s hs, e.U.conjStarAlgEquiv (q.side k s hs) ∈ D)
    (f : C × (I → X) → ℂ) (hf : Measurable f) (hb : ∃ K : ℝ, ∀ z, ‖f z‖ ≤ K)
    (hi : ∀ z x, f (redraw i z x) = f z) :
    e.U.conjStarAlgEquiv (multiplier q.law f hf hb) ∈ D := by
  refine e.holds D fun T ht => q.commute_omit i T ?_ f hf hb hi
  exact fun k hk s hs => e.commutes D ht (h k hk s hs)

end Coordinates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
