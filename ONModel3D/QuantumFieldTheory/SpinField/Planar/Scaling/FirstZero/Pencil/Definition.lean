module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Definition

/-! At parameter (w,u) the positive source is w times the original
window plus u times a new window. The negative source is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision Branch
open List (replicate)

abbrev Data := ℕ → ℕ → ℂ

def word (μ : FieldLaw 2) (A : Source) (f : RealTest) (j k : ℕ) : ℂ :=
  moment μ (replicate j (A 0) ++ replicate k f) (replicate (j+k) (A 1))

def coeff (μ : FieldLaw 2) (A : Source) (f : RealTest) : Data :=
  fun j k => word μ A f j k /
    ((j.factorial : ℂ) * k.factorial * (j+k).factorial)

def term (c : Data) (p : ℂ × ℂ) (n : ℕ × ℕ) : ℂ :=
  c n.1 n.2 * p.1 ^ n.1 * p.2 ^ n.2

def value (c : Data) : Family := fun p => ∑' n, term c p n

def row (c : Data) (k : ℕ) (w : ℂ) : ℂ := ∑' j, c j k * w ^ j

def price (μ : FieldLaw 2) (f g : RealTest) : ℝ := ‖moment μ [f] [g]‖

def Bound (c : Data) (C : ℝ) : Prop :=
  ∀ j k, ‖c j k‖ ≤ C ^ j / j.factorial * (C ^ k / k.factorial)

def Thin (c : Data) : Prop := ∀ j k, 2 ≤ k → c j k = 0

def bump (f : RealTest) : Source := ![f,0]

def vary (A : Source) (f : RealTest) (t : ℝ) : Source := A + t • bump f

def ray (F : Family) : Family := fun p => F (p.1, p.2 * p.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
end
