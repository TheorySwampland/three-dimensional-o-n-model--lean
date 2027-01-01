module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Slices

/-! Factor the state at the chosen seam. The graph with that seam deleted is obtained by removing just its wall pass from the same expression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset
open scoped Classical
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Network.Flow (Sphere Item Family Within)
open Network.Flow.Mark (Leg)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Room (Ratio Inside Outside Encloses)

variable {E J κ : Type} [CommRing E] [CommRing J] [Module J E] [Fintype κ]
    {A : ℝ} {B : Spacing} {q g : Sphere} {k : Bool} {i : Item}
    {n m : ℕ} {O : Family} {a : Fin O.1}
    (t : Sphere → Template E J κ) (ℓ : Leg → E) (y : Point 2)
local notation "X" => Branch E Sphere

open Network.Flow (innerPart outerPart unmark)
open Network.Flow.Mark.Tree (nodes)
open Network.Flow.Room (Cut)

def value (t : Sphere → Template E J κ) (ℓ : Leg → E) (A : ℝ) (B : Spacing)
    (y : Point 2) (O : Family) := forest (rule t ℓ B y) A B.val (nodes O)

def exterior (t : Sphere → Template E J κ) (ℓ : Leg → E) (A : ℝ) (B : Spacing)
    (y : Point 2) (O : Family) (a : Fin O.1) (g : Sphere) :=
  enclose (rule t ℓ B y) A B.val (outer A B.val O a) (Encloses A g) ∘
    aboveChain (rule t ℓ B y) B.val B.property g (O.2 a)

local notation "F₀" => exterior t ℓ A B y O a g
local notation "x₀" => value t ℓ A B y (innerPart B.val g O)
variable (h : Cut A B.val O g n a)
include h

theorem initial :
    value t ℓ A B y O = F₀ ((t g).wall.pass (hit y g) g x₀) := by
  rw [value,original h,Route.decompose t ℓ y h,value,lower h]
  rfl

theorem erased :
    value t ℓ A B y (unmark B.val B.property g O) = F₀ x₀ := by
  rw [value,dropped h,value,lower h]
  rfl

theorem fresh : Quiet g (!hit y g) x₀ := by
  rw [value,lower h]
  exact lower_quiet t ℓ y h

variable [IsScalarTower J E E] (V H : E →ₗ[J] J)
local notation "L" => Template.read V H

theorem opening :
    (L).root (value t ℓ A B y O) = (L).root (value t ℓ A B y (unmark B.val B.property g O)) -
      ∑ l, ∑ j, (t g).dual l j *
        if hit y g then Context.cap (t g) x₀ j * V (F₀ (Branch.leaf ((t g).front l))).base
        else (t g).rear j (x₀).base * (L).root (F₀ (Branch.leaf ((t g).front l))) := by
  rw [initial t ℓ y h,erased t ℓ y h]
  exact (full_path t ℓ y h).opening _ V H x₀ fun hk =>
    (fresh t ℓ y h).2.2 (by rw [hk]; rfl)

theorem seam :
    (L).edge (value t ℓ A B y O) g =
      ∑ l, ∑ j, (-(t g).dual l j *
        (if hit y g then (t g).rear j (x₀).base * (L).root (F₀ (Branch.leaf ((t g).front l)))
        else (t g).moved j (x₀).base * V (F₀ (Branch.leaf ((t g).front l))).base) +
          (t g).correction l j * (t g).rear j (x₀).base * V (F₀ (Branch.leaf ((t g).front l))).base) := by
  rw [initial t ℓ y h]
  exact (full_path t ℓ y h).seam _ V H x₀ (fresh t ℓ y h).1 (fresh t ℓ y h).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
