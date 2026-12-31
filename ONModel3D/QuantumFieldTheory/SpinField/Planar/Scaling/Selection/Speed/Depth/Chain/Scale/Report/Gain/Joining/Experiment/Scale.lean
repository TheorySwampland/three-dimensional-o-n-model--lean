module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Slot

/-! The side length grows by one exact block ratio at each level. The
daughter tiles give an exact partition of every regular parent tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter StatisticalMechanics
open Recovery.Layer.Band.Tree (child combine width_combine child_subset tile_combine)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (index tile center width)
open Joining.Shield.Frontier.Letter.Physical (daughter)
open scoped Classical

namespace Layout

variable {m i n k : ℕ} {z : Site} (L : Layout m)

def radius (m ℓ : ℕ) : ℕ → ℕ
  | 0 => ℓ
  | i+1 => combine m (radius m ℓ i)

theorem radius_width (m ℓ i : ℕ) :
    width (radius m ℓ i) = width ℓ * width m ^ i := by
  induction i with
  | zero => simp [radius]
  | succ i ih => rw [radius,width_combine,ih,pow_succ,mul_assoc]

def pixels (ℓ : ℕ) (j : L.Index) := tile 0 (radius m ℓ (L.level j)) (L.slot j)

def position (ℓ : ℕ) (j : L.Index) := Block.center 0 (radius m ℓ (L.level j)) (L.slot j)

theorem pixel (ℓ : ℕ) (z : ↥L.leaf) (d : ↥(box m)) :
    L.pixels ℓ (.inl (z,d)) = tile 0 ℓ (child m z.val d) := rfl

theorem daughter_position (ℓ : ℕ) (z : ↥L.nodes) (h : L.Regular z.val.1 z.val.2)
    (d : ↥(box m)) :
    L.position ℓ (daughter L z d) =
      L.position ℓ (.inr z) + (width ℓ * width m ^ z.val.1) • d.val := by
  rw [position,L.daughter_level,L.slot_daughter z h d,position]
  simp only [level,slot,radius,Block.center,zero_add,child,width_combine,mul_smul,smul_add,radius_width]

theorem daughter_pixels (ℓ : ℕ) (z : ↥L.nodes) (h : L.Regular z.val.1 z.val.2)
    (d : ↥(box m)) : L.pixels ℓ (daughter L z d) ⊆ L.pixels ℓ (.inr z) := by
  rw [pixels,L.daughter_level,L.slot_daughter z h d]
  exact child_subset 0 _ _ _ _

theorem partition (ℓ : ℕ) (z : ↥L.nodes) (h : L.Regular z.val.1 z.val.2) :
    L.pixels ℓ (.inr z) = univ.biUnion fun d => L.pixels ℓ (daughter L z d) := by
  apply Subset.antisymm
  · intro w hw
    change w ∈ tile 0 (combine m (radius m ℓ z.val.1)) z.val.2 at hw
    rw [tile_combine,Block.mem_ball] at hw
    have hd : index 0 (radius m ℓ z.val.1) w - width m • z.val.2 ∈ box m := by
      rw [← mem_move (width m • z.val.2),add_sub_cancel]
      exact hw
    refine mem_biUnion.mpr ⟨⟨_,hd⟩,mem_univ _,?_⟩
    rw [pixels,L.daughter_level,L.slot_daughter z h]
    exact Block.mem_tile.mpr (add_sub_cancel _ _).symm
  intro w hw
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hw
  exact L.daughter_pixels ℓ z h d hd

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
