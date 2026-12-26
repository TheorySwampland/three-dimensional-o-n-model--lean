module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Window

/-! First-order factors allow a finite test of half-plane stability.
The lists P and N are fixed labels. Each factor in L adds at most one
more positive (true) or negative (false) label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

open scoped ComplexConjugate

abbrev Data (I : Type) := List I → List I → ℂ
abbrev Factor (I : Type) := ℂ × Bool × I

variable {I : Type}

def gen (F : Data I) : List (Factor I) → List I → List I → ℂ
  | [], p, n => F p n
  | (a,true,x)::l, p, n => gen F l p n + a * gen F l (x::p) n
  | (a,false,x)::l, p, n => gen F l p n + a * gen F l p (x::n)

def Good (W : I → Prop) (p : List I) := ∀ x ∈ p, W x

def Allowed (W : I → Prop) (l : List (Factor I)) :=
  ∀ a ∈ l, 0 ≤ a.1.re ∧ W a.2.2

def HalfPlane (W : I → Prop) (F : Data I) : Prop :=
  ∀ (l : List (Factor I)) (p n : List I), Allowed W l → Good W p → Good W n →
    ∀ x, W x →
      0 ≤ (gen F l (x::p) n * conj (gen F l p n)).re ∧
      0 ≤ (gen F l p (x::n) * conj (gen F l p n)).re

structure Symmetric (F : Data I) : Prop where
  perm : ∀ {p p' n n'}, List.Perm p p' → List.Perm n n' → F p n = F p' n'
  neutral : ∀ p n, p.length ≠ n.length → F p n = 0
  real : ∀ p n, F p n = ((F p n).re : ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
end
