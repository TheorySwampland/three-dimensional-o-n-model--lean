module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fragment.Size

/-! Shortening the enclosing chain adds no new center or birth scale. The original subtree therefore pays for the whole gap term. -/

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

open Precision.Forest (locations scales cap charge omega_many)

theorem first_item (F : Frame κ) (x : Diagram.Data s) (j : Branch s) :
    size F.ratio.val x (first j) = ((Mark.Tree.item x) j).first := by
  cases j with
  | inl j => rfl
  | inr j =>
    change (x.2 j).2.val * F.ratio.val^0 = _
    rw [pow_zero,mul_one]
    rfl

theorem covered (F : Frame κ) (x : Diagram.Data s) (i : Chain s)
    (n : ℕ) {p : Item} (hp : p ∈ Mark.Tree.nodes (clipped F x i n)) :
    ∃ j : ↥(subtree F.protect F.ratio.val x univ (.inr i)),
      p.center = locations F.protect F.ratio.val x (.inr i) j ∧ scales F.protect F.ratio.val x (.inr i) j ≤ p.first := by
  rw [clipped,Mark.Tree.nodes_join,core_nodes] at hp
  rcases mem_union.mp hp with hp|hp
  · cases n with
    | zero =>
      rw [Mark.Tree.nodes_ring_zero] at hp
      exact (notMem_empty _ hp).elim
    | succ n =>
      rw [Mark.Tree.nodes_ring_succ,mem_singleton] at hp
      subst p
      exact ⟨⟨.inr i,Diagram.Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩⟩,rfl,
        (first_item F x (.inr i)).le⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  exact ⟨⟨j,Diagram.Forest.mem_subtree.mpr ⟨mem_univ _,Or.inr (Interior.mem.mp hj)⟩⟩,
    Mark.Tree.item_center j,(first_item F x j).le⟩

theorem clipped_gap {D L : ℝ} (n : ℕ)
    (hd : D ≤ cap F.ratio.val L x (.inr i)) :
    Flow.gaps (clipped F x i n).2 D ≤ charge F.protect F.ratio.val L x (.inr i) := by
  let v := clipped F x i n
  have h := omega_many (S := ({()} : Finset Unit)) (σ := fun _ => Fin v.1)
    (z := locations F.protect F.ratio.val x (.inr i)) (s := scales F.protect F.ratio.val x (.inr i))
    (x := fun _ k => (v.2 k).center) (r := fun _ k => (v.2 k).first) (R := fun _ => D)
    (fun _ => Diagram.positive F.ratio.property x _) (fun _ _ k => (v.2 k).first_pos)
    (fun _ _ k => covered F x i n (Mark.Tree.mem_nodes.mpr ⟨k,rfl⟩))
    (fun _ _ _ _ hne => (hne (Subsingleton.elim _ _)).elim) (fun _ _ => hd)
  rw [sum_singleton] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Fragment
end
