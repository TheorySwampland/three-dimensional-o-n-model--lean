module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen

/-! Differentiating the band agreement of a window representative.
Rotations preserve each band, so the residual and its derivative
are orthogonal to the same band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Table

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : Table ι} {B : Table κ}
    {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ} {v : Space G Δ} {i j : Fin 3}

theorem Represents.velocity (ha : A.Represents G Δ p v)
    (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ) (hij : i ≠ j)
    (hb : B.valid) (hd : HasDerivAt (fun θ => turn G Δ i j θ (vector G Δ A))
      (vector G Δ B) 0) :
    B.Represents G Δ p (angularVelocity G Δ i j v) := by
  have he : Eigen G Δ 3 v := ha.mode
  refine ⟨hb, he.velocity hc ho hij, ?_⟩
  refine ((Band G Δ p).mem_orthogonal' _).mpr fun y hy => ?_
  have hu := velocity_deriv hc ho (transverse_bound hc ho) hij he.band
  have h := (hd.sub hu).inner ℝ (hasDerivAt_const 0 y)
  rw [inner_zero_right, zero_add] at h
  refine h.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
  refine Eventually.of_forall fun θ => ?_
  change ⟪turn G Δ i j θ (vector G Δ A) - turn G Δ i j θ v, y⟫ = 0
  rw [← map_sub, turn_adjoint hc hij]
  exact ((Band G Δ p).mem_orthogonal' _).mp ha.band _ (turn_band hc ho hij (-θ) hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Table
end
