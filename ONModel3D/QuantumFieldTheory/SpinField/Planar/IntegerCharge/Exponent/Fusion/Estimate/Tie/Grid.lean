module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Triangle
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge

/-! The triangle on the lattice holds even for repeated labels and
even when different moving points round to the same site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Tie

open Scaling Scaling.Collision NonGaussian QFTInfra.Foundation
open Gram (f g)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

private theorem row (h : Quad.Data ν S z μ Δ α) (k : ℕ) (x y : Point 2) :
    g (Gram.read ν z k) x y = Quad.row ν z k x y := by
  simp only [g, Gram.read, Gram.lattice, List.map_cons, List.map_nil, siteMoment_singleton h.free]
  rfl

private theorem four (ν : State) (z : UnitFn) (k : ℕ) (P Q : Pair) :
    f (Gram.read ν z k) P Q = Quad.four ν z k P.1 P.2 Q.1 Q.2 := by
  simp only [f, Gram.read, Gram.lattice, List.map_cons, List.map_nil, Sample.site_eq]
  rfl

theorem swap (ν : State) (z : UnitFn) (k : ℕ) (P Q : Pair) :
    f (Gram.read ν z k) P Q = f (Gram.read ν z k) Q P := by
  rw [four, four, Quad.four, Quad.four, Split.U, Bridge.fourPoint_swap]

theorem nonneg (h : Quad.Data ν S z μ Δ α) (k : ℕ) (P Q : Pair) :
    0 ≤ f (Gram.read ν z k) P Q := by
  rw [four, Quad.four]
  exact mul_nonneg (by positivity) (Split.nonneg h.free ..)

theorem triangle (h : Quad.Data ν S z μ Δ α) (k : ℕ) (P Q : Pair) (w : Point 2) :
    f (Gram.read ν z k) P Q * g (Gram.read ν z k) P.1 w ≤
      f (Gram.read ν z k) P (w,Q.2) * g (Gram.read ν z k) P.1 Q.1 +
      f (Gram.read ν z k) P (Q.1,w) * g (Gram.read ν z k) P.1 Q.2 := by
  simp only [four, row h]
  exact Quad.grid_triangle h k P.1 P.2 Q.1 Q.2 w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Tie
