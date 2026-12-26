module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Axis.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Axis.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Mirror

/-! A collision against two fixed windows vanishes whenever a single
coordinate plane separates both windows from the collision center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Collision QFTInfra.Foundation
open Return (Tail)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
  {f : ℕ → RealTest} {x : Point 2} {u v : RealTest}

theorem above (h : Orbit.Sample ν S z μ Δ U) (hd : DoubleCollision μ) (hf : Concentrates f x)
    {i : Fin 3} (hu : Above x i u) (hv : Above x i v) : Vanish μ f u v := by
  obtain ⟨Q,hQ,he⟩ := axis_matrix i
  exact vanish_of_rotation h hQ (above_time h hd (rotate_concentrates hQ hf)
    (hu.rotate hQ he) (hv.rotate hQ he))

theorem below (h : Orbit.Sample ν S z μ Δ U) (hd : DoubleCollision μ) (hf : Concentrates f x)
    {i : Fin 3} (hu : Below x i u) (hv : Below x i v) : Vanish μ f u v := by
  obtain ⟨Q,hQ,he⟩ := axis_matrix i
  have hn : (-Q).transpose * (-Q) = 1 := by rw [Matrix.transpose_neg, neg_mul_neg, hQ]
  have he' (y : Point 2) : (-Q).mulVec y i = -(y 0) := by
    rw [Matrix.neg_mulVec, Pi.neg_apply, he]
  exact vanish_of_rotation h hn (above_time h hd (rotate_concentrates hn hf)
    (hu.rotate hn he') (hv.rotate hn he'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
