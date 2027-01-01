module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Block
import Mathlib.Tactic.Linarith

/-! Each upward step halves the excess radius. The cost of the complete rims only adds a polynomial margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

open Magnetic.Word.Cluster (rings Covering)
open Recovery.Layer.Band.Tree (combine)
open Block (mem_move_box)
variable {s t : Finset Cell} {L k : ℕ} {x : Site}

def radius (L k : ℕ) := 2^k + 4*L

theorem radius_mono (hk : k ≤ n) : radius L k ≤ radius L n :=
  Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) hk) _

theorem shrink (hm : 1 ≤ m) (hx : x ∈ box (radius L (k+1))) :
    Block.index 0 m x ∈ box (2^k + 2*L) := by
  have hw : 2 ≤ width m := by unfold width; omega
  have hh : radius L (k+1) ≤ (2^k + 2*L)*width m + m := by
    have := Nat.mul_le_mul_left (2^k + 2*L) hw
    unfold radius
    rw [pow_succ]
    omega
  exact Recovery.Layer.Band.Tree.index_iff.mpr (Cut.box_subset hh hx)

theorem member_cost (ha : a ∈ t) : a.cost h ≤ Cluster.cost h t :=
  single_le_sum (f := Cell.cost h) (fun _ _ => Nat.zero_le _) ha

theorem count (hh : 1 ≤ h) : t.card ≤ Cluster.cost h t := by
  calc
    _ = ∑ _ ∈ t, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum fun a _ => hh.trans (Nat.le_add_left _ _)

theorem collar (hc : a.cost h ≤ L) {y : Site} (hy : y ∈ a.core)
    (hb : y ∈ box (2^k + 2*L)) (hx : x ∈ a.rim h) :
    x ∈ box (radius L k) := by
  have hxy := norm_sub_le_norm_sub_add_norm_sub x a.z y
  rw [norm_sub_rev a.z] at hxy
  have hx' := (mem_move_box _ _ _).mp hx
  have hy' := (mem_move_box _ _ _).mp (a.core_subset h hy)
  have hu := mem_box_norm.mp hb
  have hv := (Nat.cast_le (α := ℝ)).mpr hc
  rw [mem_box_norm,radius,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hu
  linarith only [hx',hy',hu,hv,hxy,norm_le_norm_sub_add x y]

theorem reduce (hm : 1 ≤ m) (hs : S ∪ rings h s ⊆ box (radius L (k+1)))
    (ht : Covering m h s (T.image (Block.index 0 m)) t) (hT : T ⊆ S)
    (hU : U ⊆ S.image (Block.index 0 m)) (hc : Cluster.cost h t ≤ L) :
    U ∪ rings h t ⊆ box (radius L k) := by
  have he : (S ∪ rings h s).image (Block.index 0 m) ⊆ box (2^k + 2*L) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact shrink hm (hs hx)
  have h₀ := (image_subset_image (show S ⊆ S ∪ rings h s from subset_union_left)
    (f := Block.index 0 m)).trans he
  apply union_subset ((hU.trans h₀).trans (Cut.box_subset (by unfold radius; omega)))
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy,hy'⟩ := ht.touches a ha
  refine collar ((member_cost ha).trans hc) hy' (he ?_) hx
  rw [image_union,union_comm]
  exact union_subset_union (Subset.refl _) (image_subset_image hT) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
