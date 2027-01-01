module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Resolution
import Mathlib.Tactic.Positivity

/-! Every chain contributes one standard option and two options
at each marked radius. Disjoint child subtrees multiply these
counts without paying again for any ancestor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
namespace Graph

variable {κ : Type} (g : Graph) (w : Atlas.Space) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)
local notation "insideAt" => Diagram.BranchInside F.protect F.ratio.val (p)

open Diagram.Forest

def options (i : Diagram.Branch (σ)) : ℝ := 1+2*((Tree.item (p) i).marks:ℝ)

def choices (i : Diagram.Branch (σ)) :=
  ∏ j ∈ subtree F.protect F.ratio.val (p) univ i, g.options w j

theorem choices_one (i : Diagram.Branch (σ)) : 1 ≤ g.choices w F i := by
  refine one_le_prod₀ ?_
  intros
  unfold options
  exact le_add_of_nonneg_right (by positivity)

variable {g w F}

theorem branches (h : Fit F) (hl : Legal F.protect F.ratio.val (g.place w).2)
    (j : Diagram.Chain (σ)) :
    g.choices w F (.inr j) = (1+2*((((σ).2.2 j)+1:ℕ):ℝ)) *
      ∏ i ∈ g.below w F j, g.choices w F i := by
  have ha := one_lt_two.trans_le (Book.bound h)
  have hv : Diagram.Valid F.protect F.ratio.val (p) := valid_draw h.one F.ratio_ge h.ratio (P := kinds (g.place w)) (fun _ => rfl) hl
  simp only [choices,below]
  rw [← prod_biUnion (child_subtrees_disjoint hv ha h.ratio _),
    children_biUnion ha h.ratio (mem_univ _)]
  exact (mul_prod_erase _ _ (mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩)).symm

theorem forest (h : Fit F) (hl : Legal F.protect F.ratio.val (g.place w).2) :
    ∏ i ∈ g.rootsAt w F, g.choices w F i = ∏ i, (1+2*((g.word.2 i).marks:ℝ)) := by
  have ha := one_lt_two.trans_le (Book.bound h)
  have hv : Diagram.Valid F.protect F.ratio.val (p) := valid_draw h.one F.ratio_ge h.ratio (P := kinds (g.place w)) (fun _ => rfl) hl
  unfold choices rootsAt roots
  rw [← prod_biUnion (child_subtrees_disjoint hv ha h.ratio none)]
  rw [show (children F.protect F.ratio.val (p) univ none).biUnion (subtree F.protect F.ratio.val (p) univ) = univ from roots_biUnion ha h.ratio _]
  have hb : Function.Bijective (g.index w) :=
    ⟨g.indexing w F h hl,Tree.owner_first (kinds (g.place w))⟩
  refine Fintype.prod_equiv (Equiv.ofBijective _ hb) _ _ fun i => ?_
  change g.options w i = 1+2*((g.word.2 (g.index w i)).marks:ℝ)
  rw [options,placed]
  exact congrArg (fun n : ℕ => 1+2*(n:ℝ)) (marks _ _ _)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
