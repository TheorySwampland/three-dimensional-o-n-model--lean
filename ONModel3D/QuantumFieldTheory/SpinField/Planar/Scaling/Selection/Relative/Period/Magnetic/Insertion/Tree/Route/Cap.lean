module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Template
import Mathlib.Tactic.Linarith

/-! Closing either side of a cut gives the original exterior function on the inserted word or a multiplication on the interior. Both base and response are retained. -/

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

open Network.Flow (join unmark innerPart outerPart Plain Legal Apart)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Cut Small)
variable {v w : Family}

open Network.Flow.Room (triangle)

variable (h : Cut A B.val O g n a)
    (hp : Plain v) (hl : Legal A B.val v.2)
    (hu : ∀ i, Small A B.val g (v.2 i))
    (hd : ∀ i, g.2.val + A*(v.2 i).last B.val < radius ((v.2 i).center-g.1))

local notation "F₀" => exterior t ℓ A B y O a g
local notation "x₀" => value t ℓ A B y (innerPart B.val g O)
local notation "U" => value t ℓ A B y (join (outerPart B.val B.property g O) v)
local notation "D" => value t ℓ A B y (join (innerPart B.val g O) v)

include h hp hl

include hu in
theorem upper_cap : F₀ (Branch.leaf (word ℓ v)) = U := by
  have hv (i) (hi : i ∈ nodes v) : Small A B.val g i := by
    obtain ⟨i,rfl⟩ := mem_nodes.mp hi
    exact hu i
  rw [← plain t ℓ y h.ratio hp hl,value,value,nodes_join,upper h _ hv]
  rfl

include hd in
theorem lower_cap : D = Branch.leaf (word ℓ v) * x₀ := by
  rw [separate t ℓ y h.ratio,plain t ℓ y h.ratio hp hl,mul_comm]
  intro i j
  let x := (innerPart B.val g O).2 i
  have hs : radius (x.center-g.1) + A*x.last B.val < g.2.val :=
    (h.inside i).trans_le (div_le_self g.2.property.le h.ratio.one)
  change A*x.last B.val + A*(v.2 j).last B.val < radius (x.center-(v.2 j).center)
  linarith only [hs,hd j,triangle (v.2 j).center x.center g.1,
    Network.Flow.radius_flip x.center (v.2 j).center]

variable (V H : E →ₗ[J] J)
local notation "R₀" => Template.read V H

include hu in
theorem upper_read :
    V (F₀ (Branch.leaf (word ℓ v))).base = V (U).base ∧
    (R₀).root (F₀ (Branch.leaf (word ℓ v))) = (R₀).root U := by
  rw [upper_cap t ℓ y h hp hl hu]
  exact ⟨rfl,rfl⟩

include hd in
theorem lower_read :
    V (word ℓ v * (x₀).base) = V (D).base ∧ H (word ℓ v * (x₀).base) = H (D).base ∧
    H (word ℓ v * (x₀).openPart) + V (word ℓ v * (x₀).closed) = (R₀).root D := by
  rw [lower_cap t ℓ y h hp hl hd]
  refine ⟨rfl,rfl,?_⟩
  change _ = H (word ℓ v * (x₀).base - (0 * (x₀).base + word ℓ v * (x₀).missing)) +
    V (0 * (x₀).base + word ℓ v * (x₀).closed)
  simp only [Branch.openPart,mul_sub,zero_mul,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
