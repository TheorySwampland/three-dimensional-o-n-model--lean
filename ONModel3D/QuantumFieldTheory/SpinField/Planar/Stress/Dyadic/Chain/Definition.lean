module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Coefficients of the rigid-motion chain for an affine velocity

Positions are in units of the net spacing. A test at a single site
reads a translation or an angular velocity, with the latter taken
about the site itself. The coefficients include the entire alternating
sum in the mixed derivative. The factor `1 / n!` belongs to the sum
over distinct labelled sites.

For an affine symmetric strain the rigid parts are translations.
The translation chain closes at a triangle, so the terms having
four and five vertices vanish.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

abbrev Label := Fin 2 × Fin 3
abbrev Probe := Point 2 × Point 2

/-- The label `(0,j)` reads the translation along axis `j`, and
`(1,j)` reads the angular velocity around axis `j`. -/
def probe (b : Label) : Probe :=
  let e : Point 2 := Pi.single b.2 1
  if b.1 = 0 then (e, 0) else (0, e)

/-- The covector on rotations about `o` induced by a test at `x`. -/
def moment (o x : Point 2) (p : Probe) : Point 2 :=
  p.2 + p.1 ⨯₃ (x - o)

def center (x y : Point 2) : Point 2 := (1 / 2 : ℝ) • (x + y)

/-- The two-vertex coefficient, after summing over the three
rotation axes in the right inverse for translations. -/
def pair (A : Tensor) (x y : Point 2) (p q : Probe) : ℝ :=
  let m := center x y
  let a := A *ᵥ (y - x)
  (q.1 ⬝ᵥ (a ⨯₃ moment m x p) - p.1 ⬝ᵥ (a ⨯₃ moment m y q)) / 2

/-- One of the three rotation slots in an alternating triple. -/
def vertex (r w p q : Point 2) : ℝ :=
  (p ⬝ᵥ w) * (q ⬝ᵥ r) - (q ⬝ᵥ w) * (p ⬝ᵥ r)

/-- The edge `u → v` opposite `t` contributes a translation equal to
the edge's mean velocity minus that of the whole triangle. -/
def edge (A : Tensor) (x : Fin 3 → Point 2) (p : Fin 3 → Probe)
    (u v t : Point 2) : ℝ :=
  let m := center u v
  let w := (A *ᵥ ((1 / 6 : ℝ) • ((u - t) + (v - t)))) ⨯₃ (v - u)
  (vertex (moment m (x 0) (p 0)) w (p 1).1 (p 2).1 +
    vertex (moment m (x 1) (p 1)) w (p 2).1 (p 0).1 +
    vertex (moment m (x 2) (p 2)) w (p 0).1 (p 1).1) / 4

def triangle (A : Tensor) (x : Fin 3 → Point 2) (p : Fin 3 → Probe) : ℝ :=
  edge A x p (x 0) (x 1) (x 2) + edge A x p (x 1) (x 2) (x 0) +
    edge A x p (x 2) (x 0) (x 1)

/-- Coefficients of the affine chain in the local sensor basis. -/
def weight : ∀ n : ℕ, Tensor → (Fin n → Point 2) → (Fin n → Label) → ℝ
  | 2, A, x, b => pair A (x 0) (x 1) (probe (b 0)) (probe (b 1))
  | 3, A, x, b => triangle A x (probe ∘ b)
  | _, _, _, _ => 0

@[simp] theorem weight_two (A : Tensor) (x : Fin 2 → Point 2) (b : Fin 2 → Label) :
    weight 2 A x b = pair A (x 0) (x 1) (probe (b 0)) (probe (b 1)) := rfl

@[simp] theorem weight_three (A : Tensor) (x : Fin 3 → Point 2) (b : Fin 3 → Label) :
    weight 3 A x b = triangle A x (probe ∘ b) := rfl

theorem weight_zero {n : ℕ} (hn : n ≠ 2) (hm : n ≠ 3)
    (A : Tensor) (x : Fin n → Point 2) (b : Fin n → Label) :
    weight n A x b = 0 := by
  unfold weight
  split <;> first | contradiction | rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
