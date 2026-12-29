module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.ConformalCovariance
public import ONModel3D.QuantumFieldTheory.Infrastructure.Theory.Symmetry.NoetherCurrent

/-! Stress flux acting on a list of primary fields. The spin term
differentiates the polarization in the local rotating frame. -/

@[expose] public section
noncomputable section
namespace QFTInfra.CFT

open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction QFTInfra.Theory.Symmetry

/-- The conformal Killing field acts by position transport, local
dilation, and rotation of the field components. -/
def HasConformalWardIdentity {d : ℕ} {I : Type*}
    (G : SeparatedKernel d I ℝ) (T : TensorField d I) (weight : I → ℝ)
    (rotate : Frame d → I → I) : Prop :=
  ∀ g : Generator d, HasWardFlux (d := d) (I := I)
    (fun n l x y N =>
      ∑ i, ∑ j, N i * g.velocity y j * G (n + 1) (Fin.cons (T i j) l) (Fin.cons y x))
    (fun n l x i =>
      fderiv ℝ (fun p => G n l (Function.update x i p)) (x i) (g.velocity (x i)) +
      weight (l i) * g.dilation (x i) * G n l x +
      G n (Function.update l i (rotate (g.rotation (x i)) (l i))) x)

end QFTInfra.CFT
end
