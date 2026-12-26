module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Removal

/-! Group the labels of one signed spin sheet into external labels p,n
and an additional group a,b. The vertex counts include multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

def total (a : I → ℕ) : ℕ := ∑ i, a i

/-- A specified positive leg meets a negative leg in the other group. -/
def cross (q : I → ℝ) (p n a b : I → ℕ) : ℝ :=
  ∑ i, ∑ j, (p i : ℝ) * b j * response g q i j *
    residual g q ((p - Pi.single i 1) + a) (n + (b - Pi.single j 1))

/-- One positive label from the added group is assigned to the outside. -/
def single (q : I → ℝ) (p n a b : I → ℕ) : ℝ :=
  ∑ i, (a i : ℝ) * residual g q (p + Pi.single i 1) n *
    residual g q (a - Pi.single i 1) b

/-- When two positive legs necessarily meet external labels. -/
def twice (q : I → ℝ) (p n a b : I → ℕ) : ℝ :=
  ∑ i, ∑ j, (p i : ℝ) * b j * response g q i j *
    cross g q (p - Pi.single i 1) n a (b - Pi.single j 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
end
