module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Definition
import Mathlib.Tactic.Linarith

/-! Partition a wall by the cubic grid. Equality of the three residues
modulo eight separates the small neighbourhoods of distinct cells.
Count full cells in order to use a bound on volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall.Grid

open Finset StatisticalMechanics
open Window.Ramp.Budget.Geometry (cell corner cell_corner cell_iff cell_dist cell_cover)
open Window.Bridge (in_cube)
open NonGaussian.Encounter (cube cube_card)

variable {w : ℕ} {u v x : Site} {Y : Finset Site}

def labels (w : ℕ) (Y : Finset Site) := Y.image (cell w)
def sites (w : ℕ) (Y : Finset Site) (u : Site) := Y.filter fun x => cell w x = u
def filled (w : ℕ) (Y : Finset Site) :=
  (labels w Y).biUnion fun u => cube (corner w u) w

theorem site_exists (h : u ∈ labels w Y) : ∃ x ∈ Y, cell w x = u := mem_image.mp h

theorem partition (w : ℕ) (Y : Finset Site) :
    univ.biUnion (fun i : ↥(labels w Y) => sites w Y i.val) = Y := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  exact fun hx => mem_biUnion.mpr ⟨⟨cell w x,mem_image_of_mem _ hx⟩,mem_univ _,
    mem_filter.mpr ⟨hx,rfl⟩⟩

theorem disjoint (h : u ≠ v) : Disjoint (sites w Y u) (sites w Y v) :=
  disjoint_left.mpr fun _ hx hy => h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

theorem fits (hw : 0 < w) (Y : Finset Site) (u : Site) :
    sites w Y u ⊆ move (corner w u) (box w) := by
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact cell_cover hw x

theorem filled_card (hw : 0 < w) (Y : Finset Site) :
    (filled w Y).card = (labels w Y).card * w^3 := by
  have hd : ((labels w Y : Finset Site) : Set Site).PairwiseDisjoint
      (fun u => cube (corner w u) w) := by
    intro u _ v _ huv
    exact disjoint_left.mpr fun _ hx hy =>
      huv (((cell_iff hw).mpr hx).symm.trans ((cell_iff hw).mpr hy))
  rw [filled,card_biUnion hd]
  simp only [cube_card,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem near (hw : 0 < w) (hx : x ∈ filled w Y) : ∃ y ∈ Y, dist x y ≤ w := by
  obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy,he⟩ := site_exists hu
  exact ⟨y,hy,cell_dist hw (((cell_iff hw).mpr hx).trans he.symm)⟩

def residue (u : Site) : Fin 3 → Fin 8 := fun i => ⟨(u i % 8).toNat,by omega⟩
def count := Fintype.card (Fin 3 → Fin 8)
def paint (u : Site) : ℕ := (Fintype.equivFin _ (residue u)).val

theorem paint_lt (u : Site) : paint u < count := (Fintype.equivFin _ (residue u)).isLt

theorem far (w : ℕ) (hne : u ≠ v) (hc : paint u = paint v) :
    8*(w:ℝ) ≤ dist (corner w u) (corner w v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have he : residue u = residue v := (Fintype.equivFin _).injective (Fin.ext hc)
  have hm : (u i % 8).toNat = (v i % 8).toNat := congrArg Fin.val (congrFun he i)
  refine le_trans ?_ (dist_le_pi_dist _ _ i)
  rw [Int.dist_eq]
  have h : (8:ℤ) * w ≤ |corner w u i - corner w v i| := by
    rw [corner,corner,← sub_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg w)]
    have hh : (8:ℤ) ≤ |u i-v i| := by
      by_contra! hs
      rw [abs_lt] at hs
      omega
    exact mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg _)
  exact_mod_cast h

theorem separated (hw : 0 < w) (hne : u ≠ v) (hc : paint u = paint v) :
    Disjoint (move (corner w u) (box (2*w+1))) (move (corner w v) (box (2*w+1))) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have ha := in_cube.mp hx
  have hb := in_cube.mp hy
  have he := dist_triangle (corner w u) x (corner w v)
  rw [dist_comm (corner w u) x] at he
  push_cast at ha hb
  linarith only [ha,hb,he,far w hne hc,show 1 ≤ (w:ℝ) by exact_mod_cast hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall.Grid
end
