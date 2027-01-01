module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Choices
import Mathlib.Tactic.Positivity

/-! Keep each original item cost once in its chain subtree.
The physical reserve is added to this multiplicative cost and
passed down only through disjoint regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word Network

namespace Graph

variable {κ : Type}
    (g : Graph) (w : Atlas.Space) (F : Frame κ)
local notation "σ" => form (kinds (g.place w))
local notation "p" => Tree.data (g.place w)

open Mixed.Terminal
open Diagram.Forest (children children_incomparable child_inside)

open Diagram.Forest
open Real (exp)
variable {C a d s η : ℝ}

def debit (F : Frame κ) (C a : ℝ) (i : Diagram.Branch (σ)) :=
  ∏ j ∈ subtree F.protect F.ratio.val (p) univ i,
    C * a^(Tree.item (p) j).marks

def credit (F : Frame κ) (C a d s η : ℝ) (i : Diagram.Branch (σ)) :=
  g.debit w F C a i * exp (η * g.fund w F d s i)

variable {g w F}

theorem debit_pos (hC : 0 < C) (ha : 0 < a) (i : Diagram.Branch (σ)) :
    0 < g.debit w F C a i :=
  prod_pos fun _ _ => mul_pos hC (pow_pos ha _)

theorem debit_chain (h : Fit F) (hl : Legal F.protect F.ratio.val (g.place w).2)
    (j : Diagram.Chain (σ)) :
    g.debit w F C a (.inr j) = (C*a^((σ).2.2 j+1)) *
      ∏ i ∈ g.below w F j, g.debit w F C a i := by
  have ha := one_lt_two.trans_le (Book.bound h)
  have hv : Diagram.Valid F.protect F.ratio.val (p) := valid_draw h.one F.ratio_ge h.ratio (P := kinds (g.place w)) (fun _ => rfl) hl
  simp only [debit,below]
  rw [← prod_biUnion (child_subtrees_disjoint hv ha h.ratio _),
    children_biUnion ha h.ratio (mem_univ _)]
  exact (mul_prod_erase _ _ (mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩)).symm

theorem debit_total (h : Fit F) (hl : Legal F.protect F.ratio.val (g.place w).2) :
    ∏ i ∈ g.rootsAt w F, g.debit w F C a i = C^g.word.1 * a^count g.word.2 := by
  have ha := one_lt_two.trans_le (Book.bound h)
  have hv : Diagram.Valid F.protect F.ratio.val (p) := valid_draw h.one F.ratio_ge h.ratio (P := kinds (g.place w)) (fun _ => rfl) hl
  unfold debit rootsAt roots
  rw [← prod_biUnion (child_subtrees_disjoint hv ha h.ratio none)]
  rw [show (children F.protect F.ratio.val (p) univ none).biUnion (subtree F.protect F.ratio.val (p) univ) = univ from roots_biUnion ha h.ratio _]
  have hb : Function.Bijective (g.index w) :=
    ⟨g.indexing w F h hl,Tree.owner_first (kinds (g.place w))⟩

  rw [show C^g.word.1 * a^count g.word.2 =
      ∏ i, C*a^(g.word.2 i).marks by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,count,Finset.prod_pow_eq_pow_sum]]
  refine Fintype.prod_equiv (Equiv.ofBijective _ hb) _ _ fun i => ?_
  rw [placed]
  exact congrArg (fun n : ℕ => C*a^n) (marks _ _ _)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
