module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fragment.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Price

/-! Multiply once over the strict descendants. Their branch lengths count precisely the marks of the copied interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Fragment

open Critical Finset
open Network Network.Flow
open Network.Flow.Mark (Book Leg token)
open QFTInfra.Foundation (Point radius)
open Chain.Scale.Report.Gain.Joining
open Depth.Radial.Magnetic.Word
open Network.Diagram (Shape Chain Branch first last center size)
open Diagram.Forest (children subtree)
open Spherical.Mixed
open Spherical.Mixed.Interior (domain)
open scoped Classical

variable {κ : Type} {s : Shape} {F : Frame κ} {x : Diagram.Data s}
    {i : Chain s} {j : Branch s} {n : ℕ}

open Diagram.Forest (inside_ne length mem_subtree child_subtrees_disjoint children_biUnion)
open Precision.Forest (budget factor weight charge)

theorem domain_eq (h : Fit F) (x : Diagram.Data s) (i : Chain s) :
    (domain F.protect F.ratio.val x (Sum.inr i)) = (subtree F.protect F.ratio.val x univ (.inr i)).erase (.inr i) := by
  ext j
  rw [Interior.mem,mem_erase,mem_subtree]
  constructor
  · intro hv
    refine ⟨?_,mem_univ _,Or.inr hv⟩
    exact inside_ne (one_lt_two.trans_le (Book.bound h)) h.ratio hv
  rintro ⟨hne,_,hu⟩
  exact hu.resolve_left hne

theorem length_item (x : Diagram.Data s) (j : Branch s) :
    ((Mark.Tree.item x) j).marks = length j := by cases j <;> rfl

theorem core_count (F : Frame κ) (x : Diagram.Data s) (i : Chain s) :
    Flow.count (core F x i).2 = ∑ j ∈ (domain F.protect F.ratio.val x (Sum.inr i)), length j := by
  change (∑ k : Fin (domain F.protect F.ratio.val x (Sum.inr i)).card, ((Mark.Tree.item x) (atIndex F x i k)).marks) = _
  simp only [length_item]
  rw [← sum_attach (domain F.protect F.ratio.val x (Sum.inr i)),← univ_eq_attach]
  exact Fintype.sum_equiv (domain F.protect F.ratio.val x (Sum.inr i)).equivFin.symm _ _ fun _ => rfl

theorem clipped_count (F : Frame κ) (x : Diagram.Data s) (i : Chain s) (n : ℕ) :
    Flow.count (clipped F x i n).2 = n + Flow.count (core F x i).2 := by
  rw [clipped,Flow.count_join,Flow.count_ring]

theorem clipped_size (F : Frame κ) (x : Diagram.Data s) (i : Chain s) (n : ℕ) :
    (clipped F x i n).1 ≤ (core F x i).1 + 1 := by
  change (Flow.ring (x.2 i) n).1 + _ ≤ _
  cases n <;> simp [Flow.ring,add_comm]

theorem budget_eq (ha : Fit F) (hx : Drawn F x) (L C ρ γ : ℝ) (i : Chain s) :
    budget F.protect F.ratio.val L C ρ γ x (.inr i) =
      C^(core F x i).1 * ρ^Flow.count (core F x i).2 *
        Real.exp (γ * charge F.protect F.ratio.val L x (.inr i)) := by
  unfold budget factor
  have hA := one_lt_two.trans_le (Book.bound ha)
  rw [← Finset.prod_biUnion (child_subtrees_disjoint hx.valid hA ha.ratio _),
    children_biUnion hA ha.ratio (mem_univ _),← domain_eq ha x i]
  simp only [Precision.Forest.weight,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,core_count]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Fragment
end
