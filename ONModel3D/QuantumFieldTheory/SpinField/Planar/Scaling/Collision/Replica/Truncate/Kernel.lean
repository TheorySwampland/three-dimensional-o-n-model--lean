module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Definition

/-! After flipping an internal group, the second copy splits into two
independent leaves. Keep its two actual factors throughout the sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

def leaf (w : I → ℝ) (h l : I → ℕ) : Table I :=
  fun p n s t => Group.mix w (fun a b =>
    residual g 1 (p+a) (n+b) * residual g 1 s t * residual g 1 (h+a) (l+b))

def bare : Table I :=
  fun p n s t => residual g 1 p n * residual g 1 s t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
end
