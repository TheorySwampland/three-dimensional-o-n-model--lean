module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Cut

/-! The lower state is fresh at the distinguished mark, and the upper function and full exterior transport its readings along paths. -/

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

open Network.Flow.Room (Cut)
open Network.Flow.Mark.Tree (branch_induction mem_children child_inside product)
variable (h : Cut A B.val O g n a)

local notation "R" => rule t ℓ B y
local notation "Γ" => enclose R A B.val (outer A B.val O a) (Encloses A g)
local notation "Y" => forest R A B.val (inner A B.val O a)

include h

theorem inner_quiet : Quiet g (!hit y g) Y := by
  let s := inner A B.val O a
  have hv (i : Item) (hi : i ∈ s) : Inside A B.val g i := by
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨l,rfl⟩ := Network.Flow.Mark.Tree.mem_nodes.mp hi
    have hl : l ≠ a := by
      rintro rfl
      exact Network.Flow.Room.within_excludes h.ratio hi' hi'
    exact (h.mark.within_iff h.ratio (h.legal hl)).mp hi'
  have hs : ∀ i ∈ s, Quiet g (!hit y g) (states R A B.val s i) := by
    refine branch_induction h.ratio.one h.ratio.large.le fun i hi ih => ?_
    rw [solves R h.ratio.one h.ratio.large.le i hi]
    exact under t ℓ y h.ratio (hv i hi) (Quiet.prod ih)
  exact Quiet.prod (fun i hi => hs i (mem_children.mp hi).1)

theorem lower_quiet :
    Quiet g (!hit y g) (belowChain R B.val g (O.2 a) Y) := by
  rw [belowChain]
  split
  · rename_i hi
    exact under t ℓ y h.ratio (h.mark.low h.ratio hi).2.1 (inner_quiet t ℓ y h)
  exact inner_quiet t ℓ y h

variable [IsScalarTower J E E]

theorem upper_path :
    Path J g (hit y g) (aboveChain R B.val B.property g (O.2 a)) := by
  by_cases hi : (g,O.2 a) ∈ Network.Flow.highSet B.val
  · have he : aboveChain R B.val B.property g (O.2 a) =
        R (Network.Flow.highItem B.val B.property g (O.2 a)) :=
      funext fun _ => ite_eq_left hi
    rw [he]
    exact above_path t ℓ y h.ratio (h.mark.high_encloses h.ratio hi) _
  have he : aboveChain R B.val B.property g (O.2 a) = id :=
    funext fun _ => ite_eq_right hi
  rw [he]
  exact Path.identity

theorem exterior_path : Path J g (hit y g) Γ :=
  route h R J (hit y g) (fun _ _ hi => above_path t ℓ y h.ratio hi _) (fun _ hi hn _ hx =>
    beside t ℓ y h.ratio (mem_outside h hi).2 hn hx)

theorem full_path : Path J g (hit y g) (Γ ∘ aboveChain R B.val B.property g (O.2 a)) :=
  (exterior_path t ℓ y h).comp (upper_path t ℓ y h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
