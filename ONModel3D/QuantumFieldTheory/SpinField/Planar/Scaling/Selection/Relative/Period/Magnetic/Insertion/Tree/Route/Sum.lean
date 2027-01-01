module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Cap

/-! The exterior is linear on inserted words in both readings. Rear functionals on the lower state can therefore be evaluated with the same finite coefficient menu. -/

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

variable {ι : Type} [Fintype ι] {P : Branch E Sphere → Branch E Sphere}
    (V H : E →ₗ[J] J) (c : ι → J) (z : ι → E)
local notation "L" => Template.read V H

omit [Fintype κ] in
theorem leaf_sum (h : Path J g k P) :
    V (P (Branch.leaf (∑ i, c i • z i))).base = ∑ i, c i * V (P (Branch.leaf (z i))).base ∧
    (L).root (P (Branch.leaf (∑ i, c i • z i))) =
      ∑ i, c i * (L).root (P (Branch.leaf (z i))) := by
  obtain ⟨f,hf,_,hs⟩ := h _ (Context.linear_start V H)
  have hv (x : E) : V (P (Branch.leaf x)).base = f.value x :=
    (hs (Branch.leaf x)).1
  have hr (x : E) : (L).root (P (Branch.leaf x)) = f.variation x + f.sibling x :=
    ((Context.read_start (P (Branch.leaf x)) L).symm.trans (hs _).2.1).trans
      (Context.read_outside f _ (Branch.leaf_outside x))
  simp only [hv,hr,map_sum,hf.value,hf.variation,hf.sibling,sum_add_distrib,mul_add,and_self]

variable (h : Cut A B.val O g n a) (W : ι → Family)
    (hp : ∀ i, Plain (W i)) (hl : ∀ i, Legal A B.val (W i).2)

local notation "F₀" => exterior t ℓ A B y O a g
local notation "x₀" => value t ℓ A B y (innerPart B.val g O)
local notation "U" => (fun i => value t ℓ A B y (join (outerPart B.val B.property g O) (W i)))
local notation "D" => (fun i => value t ℓ A B y (join (innerPart B.val g O) (W i)))

include h hp hl

theorem upper_sum [IsScalarTower J E E] (hu : ∀ i j, Small A B.val g ((W i).2 j))
    {l : κ} (he : (t g).front l = ∑ i, c i • word ℓ (W i)) :
    V (F₀ (Branch.leaf ((t g).front l))).base = ∑ i, c i * V (U i).base ∧
    (L).root (F₀ (Branch.leaf ((t g).front l))) = ∑ i, c i * (L).root (U i) := by
  rw [he]
  have hh := leaf_sum V H c (fun i => word ℓ (W i)) (full_path t ℓ y h)
  change V (F₀ (Branch.leaf (∑ i, c i • word ℓ (W i)))).base =
      ∑ i, c i * V (F₀ (Branch.leaf (word ℓ (W i)))).base ∧
    (L).root (F₀ (Branch.leaf (∑ i, c i • word ℓ (W i)))) =
      ∑ i, c i * (L).root (F₀ (Branch.leaf (word ℓ (W i)))) at hh
  simpa only [fun i => upper_cap t ℓ y h (hp i) (hl i) (hu i)] using hh

theorem lower_sum
    (hd : ∀ i j, g.2.val + A*((W i).2 j).last B.val < radius (((W i).2 j).center-g.1))
    {l : κ} (he : ∀ x, (t g).rear l x = ∑ i, c i * V (word ℓ (W i) * x))
    (hm : ∀ x, (t g).moved l x = ∑ i, c i * H (word ℓ (W i) * x)) :
    (t g).rear l (x₀).base = ∑ i, c i * V (D i).base ∧
    (t g).moved l (x₀).base = ∑ i, c i * H (D i).base ∧
    Context.cap (t g) x₀ l = ∑ i, c i * (L).root (D i) := by
  have hh i := lower_read t ℓ y h (hp i) (hl i) (hd i) V H
  rw [he,hm,Context.cap,hm,he,← sum_add_distrib]
  refine ⟨sum_congr rfl (fun i _ => congrArg (c i * ·) (hh i).1),
    sum_congr rfl (fun i _ => congrArg (c i * ·) (hh i).2.1),
    sum_congr rfl (fun i _ => ?_)⟩
  rw [← mul_add]
  exact congrArg (c i * ·) (hh i).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
