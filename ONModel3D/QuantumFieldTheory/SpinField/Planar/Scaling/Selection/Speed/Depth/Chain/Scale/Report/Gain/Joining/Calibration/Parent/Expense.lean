module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Raw

/-! Bare parent costs depend on the fixed lattice, not the parent site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic.Packing (Grid)
open Register (Packet support output)
open Cluster (child child_mem child_output Scheme)
open Support (Space)
open Precision.Raise (Record word)
open Precision.Activity (size)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ q : ℝ}
    {m n : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (z : Site) (S : Finset (Grid m)) (i : Grid m)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Slot.Mass F u)

open Precision.Raise (shrinkCost)

def charge (F : Frame κ) (η : Wide) (r : ℝ) (S : Finset (Grid m)) (i : Grid m)
    (U : A → Slot.Mass F u) :=
  (Real.exp η.val * shrinkCost F η (width m:ℝ)⁻¹ ^ (1+(S.erase i).card)) *
    (Real.exp η.val * (Real.exp η.val * (shrinkCost F η r * size U)^(S.erase i).card))

theorem free_card : (free z S i).card = (S.erase i).card :=
  card_image_of_injective _ (injective z)

theorem union_card : (Register.support (child z i) ∪ free z S i).card = 1+(S.erase i).card := by
  rw [card_union_of_disjoint (disjoint z S i),free_card,occupied,card_singleton]

theorem expense :
    size (raw g l η z S i d U) ≤ charge F η r S i U * size (d {address z i}) := by
  refine (Precision.Raise.raw_expense g η (packet g z i).1 l.edge (disjoint z S i)
    l.small l.lattice (child_output z i).subset (covers z S i) d U).trans_eq ?_
  have he : (∏ j, size (d (Cluster.site (packet g z i).1 j))) = size (d {address z i}) := by
    have he (j) : Cluster.site (packet g z i).1 j = {address z i} := Precision.Raise.site_child _ _ _ _
    refine Eq.trans (prod_congr rfl (fun j _ => congrArg (fun X => size (d X)) (he j))) ?_
    rw [prod_const,card_univ,Fintype.card_fin,child,card_singleton,pow_one]
  rw [he,union_card,free_card,charge]
  ring

include g in
theorem charge_nonneg : 0 ≤ charge F η r S i U := by
  have h := g.geometry.step
  have hw := Letter.Period.Magnetic.Report.mesh_pos m
  have hu : 0 ≤ size U := sum_nonneg fun _ _ => norm_nonneg _
  unfold charge shrinkCost
  positivity

theorem budget (p : Law A) {Z : ℝ} (ht : ∀ y : Site, size (bare d p {y}) ≤ Z)
    (pad : A) (K : Word A m → Law A) :
    size (old g l η z S i (bare d p) U pad K) ≤ charge F η r S i U * Z :=
  (old_cost g l η z S i _ U pad K).trans ((expense g l η z S i _ U).trans
    (mul_le_mul_of_nonneg_left (ht _)
      (charge_nonneg g η S i U)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
