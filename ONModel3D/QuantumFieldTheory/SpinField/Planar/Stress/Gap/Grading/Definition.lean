module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Flux generators on the real insertion space

The rotation axes are T₀ = M₁₂, T₁ = M₂₀ and T₂ = M₀₁. The axial
commutators carry a minus sign for this convention. The wall coordinate
is the distance between the point and its image, twice the mirror height.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading


abbrev Form (W : Type*) [AddCommGroup W] [Module ℝ W] := W →ₗ[ℝ] W →ₗ[ℝ] ℝ

structure Positive {W : Type*} [AddCommGroup W] [Module ℝ W] (B : Form W) : Prop where
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x

structure Action (W : Type*) [AddCommGroup W] [Module ℝ W] where
  D : Module.End ℝ W
  P : Fin 3 → Module.End ℝ W
  K : Fin 3 → Module.End ℝ W
  T : Fin 3 → Module.End ℝ W

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def M (A : Action W) : Fin 3 → Fin 3 → Module.End ℝ W
  | 0, 1 => A.T 2
  | 1, 0 => -A.T 2
  | 1, 2 => A.T 0
  | 2, 1 => -A.T 0
  | 2, 0 => A.T 1
  | 0, 2 => -A.T 1
  | _, _ => 0

/-- Commutators with the geometric sign convention for the fluxes. -/
structure Law (A : Action W) : Prop where
  dp : ∀ i x, A.D (A.P i x) = A.P i (A.D x) + A.P i x
  dk : ∀ i x, A.D (A.K i x) = A.K i (A.D x) - A.K i x
  dt : ∀ i x, A.D (A.T i x) = A.T i (A.D x)
  kp : ∀ i j x, A.K i (A.P j x) = A.P j (A.K i x) +
    (if i = j then (2 : ℝ) • A.D x else 0) - (2 : ℝ) • A.M i j x
  kk : ∀ i j x, A.K i (A.K j x) = A.K j (A.K i x)
  mp : ∀ i j k x, A.M i j (A.P k x) = A.P k (A.M i j x) +
    (if j = k then A.P i x else 0) - (if i = k then A.P j x else 0)
  rotateK : ∀ i j k x, A.M i j (A.K k x) = A.K k (A.M i j x) +
    (if j = k then A.K i x else 0) - (if i = k then A.K j x else 0)
  bracket : ∀ i j x, A.T i (A.T j x) - A.T j (A.T i x) = -A.M i j x

structure Primary (A : Action W) (d : ℝ) (x : W) : Prop where
  eigen : A.D x = d • x
  kill : ∀ i, A.K i x = 0

def Scalar (A : Action W) (x : W) : Prop := ∀ i, A.T i x = 0

def laplace (A : Action W) (x : W) : W := ∑ i, A.P i (A.P i x)

def casimir (A : Action W) (x : W) : W := -(∑ i, A.T i (A.T i x))

/-- m is twice the flux spin. -/
def Spin (A : Action W) (m : ℕ) (x : W) : Prop :=
  A.casimir x = (((m : ℝ)/2) * ((m : ℝ)/2 + 1)) • x

structure Radial (A : Action W) (B : Form W) : Prop extends Positive B where
  adj : ∀ i x y, B (A.P i x) y = B x (A.K i y)

/-- The plane is one half unit below the origin. Only the special
conformal adjoint is needed to recover every radial adjoint. -/
structure Plane (A : Action W) (B : Form W) : Prop extends Positive B where
  normal : ∀ x y, B (A.K 2 x) y =
    B x (A.P 2 y + (2 : ℝ) • A.D y + A.K 2 y)
  tangent : ∀ i, i ≠ 2 → ∀ x y, B (A.K i x) y =
    B x (A.P i y - (2 : ℝ) • A.M 2 i y - A.K i y)

/-- L is the actual normal derivative minus the normal flux translation. -/
structure Heat (A : Action W) (H : ℝ → Form W) (L : Module.End ℝ W) : Prop where
  positive : ∀ r, 0 < r → Positive (H r)
  normal : ∀ r, 0 < r → ∀ x y, H r (A.K 2 x) y =
    H r x (A.K 2 y + (2*r) • A.D y + r^2 • A.P 2 y)
  translate : ∀ r, 0 < r → ∀ x y, H r (A.P 2 x) y = H r x (A.P 2 y)
  residual : ∀ r, 0 < r → ∀ x y, H r (L x) y = H r x (L y)
  commuteD : ∀ x, A.D (L x) = L (A.D x)
  commuteK : ∀ i x, A.K i (L x) = L (A.K i x)
  derivative : ∀ r, 0 < r → ∀ x y,
    HasDerivAt (fun s => H s x y) (H r (A.P 2 x + L x) y) r
  monotone : ∀ x, AntitoneOn (fun r => H r x x) (Set.Ioi 0)

end Action


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
