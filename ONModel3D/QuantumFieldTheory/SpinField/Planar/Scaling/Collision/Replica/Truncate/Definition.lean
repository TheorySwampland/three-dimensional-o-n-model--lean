module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series

/-! External words with two sheets. A removed leg was either already
present in the word or supplied by the other vertical field. In the
latter case a leg is left on the opposite sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge Sector
open Collision.Group (mix SummableAt)

abbrev Table (I : Type) := (I → ℕ) → (I → ℕ) → (I → ℕ) → (I → ℕ) → ℝ

variable {I E : Type} [Fintype I]

def lift (v : I → ℝ) (F : Table I) : Table I :=
  fun p n s t => mix v (fun c d => F (p+c) (n+d) (s+c) (t+d))

def Converges (v : I → ℝ) (F : Table I) : Prop :=
  ∀ p n s t, SummableAt v (fun c d => F (p+c) (n+d) (s+c) (t+d))

variable [Fintype E] [DecidableEq I] (g : Graph I E)

def cutP (v : I → ℝ) (i : I) (F : Table I) : Table I :=
  fun p n s t => ∑ h, response g 1 h i *
    ((p h : ℝ) * F (p - Pi.single h 1) n s t + v h * F p n (s + Pi.single h 1) t)

def cutN (v : I → ℝ) (i : I) (F : Table I) : Table I :=
  fun p n s t => ∑ h, response g 1 h i *
    ((n h : ℝ) * F p (n - Pi.single h 1) s t + v h * F p n s (t + Pi.single h 1))

def pairs (w : I → ℝ) (F : I → I → Table I) : Table I :=
  fun p n s t => ∑ i, ∑ j, w i * w j * F i j p n s t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
end
