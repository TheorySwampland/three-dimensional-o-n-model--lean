module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subdivisions of an odd tile into equal rooms. A room of a child tile
is a room of the parent at the product depth, and a room at a product
depth lies in one room at the first depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter.Piece hiding child
open Recovery.Layer.Band.Tree (combine child child_subset width_combine)
open Block (width tile)
open scoped Classical

variable {c i x : Site} {L N M g : ℕ}

/-- Indices at a product depth. -/
def pairIndex (N M : ℕ) : Index N × Index M ≃ Index (N*M) :=
  (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => Fin N) fun _ => Fin M).symm.trans
    (Equiv.piCongrRight fun _ => finProdFinEquiv)

theorem next_pair (a : Index N) (b : Index M) (p : Position) :
    next (pairIndex N M (a,b)) p = next b (next a p) := by
  funext k
  have h : ((pairIndex N M (a,b)) k).val = (b k).val + M * (a k).val := rfl
  unfold next
  rw [h]
  push_cast
  ring

theorem cell_pair (a : Index N) (b : Index M) :
    cell c L i (a,b) = room c L i (pairIndex N M (a,b)) := by
  ext x
  simp only [cell,room,Finset.mem_filter,and_assoc]
  refine and_congr_right fun hx => ?_
  rw [next_pair]
  refine and_iff_right_of_imp fun h k => ?_
  have hk := h k
  have ha := (a k).isLt
  have hb : (0:ℝ) ≤ (b k).val := Nat.cast_nonneg _
  have hb' : ((b k).val : ℝ) + 1 ≤ M := by exact_mod_cast (b k).isLt
  have hM : (0:ℝ) < M := by linarith only [hb,hb']
  change M * next a (position c L i x) k - (b k).val ∈ Set.Ico (0:ℝ) 1 at hk
  constructor
  · by_contra! hn
    have := mul_neg_of_pos_of_neg hM hn
    linarith only [hk.1,this,hb]
  · by_contra! hn
    have := mul_le_mul_of_nonneg_left hn hM.le
    linarith only [hk.2,this,hb']

theorem room_pair_subset (a : Index N) (b : Index M) :
    room c L i (pairIndex N M (a,b)) ⊆ room c L i a := by
  rw [← cell_pair]
  exact Finset.filter_subset _ _

theorem room_full (hN : 0 < N) (hx : x ∈ tile c L i) : ∃ a : Index N, x ∈ room c L i a := by
  obtain ⟨a,ha⟩ := (position_inside hx).exists_next hN
  exact ⟨a,Finset.mem_filter.mpr ⟨hx,ha⟩⟩

theorem room_apart : Pairwise fun a b : Index N => Disjoint (room c L i a) (room c L i b) :=
  fun _ _ h => Finset.disjoint_left.mpr fun _ hx hy =>
    h (unique (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)

theorem room_diameter (hN : 0 < N) {a : Index N} {z : Site} (hx : x ∈ room c L i a)
    (hz : z ∈ room c L i a) : ‖x-z‖ ≤ (N:ℝ)⁻¹ * width L :=
  position_close (by positivity) (close hN (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hz).2)

private theorem mem_radius {d : Site} : d ∈ box g ↔ ∀ k, -(g:ℤ) ≤ d k ∧ d k ≤ g := by
  rw [Critical.mem_box_norm,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg g)]
  refine forall_congr' fun k => ?_
  rw [Int.norm_eq_abs,abs_le]
  norm_cast

/-- The digits of a child in the box of radius g. -/
def digit (g : ℕ) : ↥(box g) ≃ Index (width g) where
  toFun d k := ⟨(d.val k + g).toNat,by
    have h := mem_radius.mp d.property k
    unfold width
    omega⟩
  invFun a := ⟨fun k => (a k).val - g,by
    refine mem_radius.mpr fun k => ?_
    have h := (a k).isLt
    unfold width at h
    omega⟩
  left_inv d := Subtype.ext (funext fun k => by
    have h := mem_radius.mp d.property k
    change (((d.val k + g).toNat : ℤ) - g) = d.val k
    omega)
  right_inv a := funext fun k => Fin.ext (by
    change (((a k).val : ℤ) - g + g).toNat = (a k).val
    omega)

theorem digit_cast (d : ↥(box g)) (k : Fin 3) : ((digit g d k).val : ℝ) = (d.val k : ℝ) + g := by
  have h := mem_radius.mp d.property k
  have he : (((digit g d k).val : ℤ)) = d.val k + g := by
    change (((d.val k + g).toNat : ℤ)) = _
    omega
  exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) he

theorem next_child (d : ↥(box g)) (x : Site) :
    next (digit g d) (position c (combine g L) i x) = position c L (child g i d) x := by
  funext k
  have hL : (0:ℝ) < width L := Nat.cast_pos.mpr (Block.width_pos L)
  have hg : (0:ℝ) < width g := Nat.cast_pos.mpr (Block.width_pos g)
  have hw : (width g : ℝ) = 2*g+1 := by simp [width]
  unfold next position
  rw [digit_cast,width_combine]
  have h₁ : ((Block.center c (combine g L) i k : ℤ) : ℝ) = c k + width L * width g * i k := by
    simp only [Block.center,Pi.add_apply,Pi.smul_apply,width_combine]
    rw [nsmul_eq_mul]
    push_cast
    ring
  have h₂ : ((Block.center c L (child g i d) k : ℤ) : ℝ) =
      c k + width L * (width g * i k + d.val k) := by
    simp only [Block.center,child,Pi.add_apply,Pi.smul_apply]
    rw [nsmul_eq_mul,nsmul_eq_mul]
    push_cast
    ring
  rw [h₁,h₂]
  push_cast
  field_simp
  rw [hw]
  ring

theorem room_child (d : ↥(box g)) (a : Index N) :
    room c (combine g L) i (pairIndex (width g) N (digit g d,a)) = room c L (child g i d) a := by
  ext x
  simp only [room,Finset.mem_filter]
  rw [next_pair,next_child]
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨child_subset c L g i d h.1,h.2⟩⟩
  have hx := h.1
  rw [Recovery.Layer.Band.Tree.tile_combine,Block.mem_ball,
    ← add_sub_cancel (width g • i) (Block.index c L x),mem_move] at hx
  have ht : x ∈ tile c L (Block.index c L x) := Block.mem_tile.mpr rfl
  obtain ⟨e,he⟩ : ∃ e : ↥(box g), child g i e = Block.index c L x :=
    ⟨⟨_,hx⟩,add_sub_cancel _ _⟩
  have hin := position_inside (he ▸ ht : x ∈ tile c L (child g i e))
  rw [← next_child] at hin
  have hd : Inside (next (digit g d) (position c (combine g L) i x)) := by
    have hp := (Finset.mem_filter.mp ((cell_pair (c := c) (L := combine g L) (i := i) (digit g d) a) ▸
      (Finset.mem_filter.mpr ⟨h.1,by rw [next_pair,next_child]; exact h.2⟩ :
        x ∈ room c (combine g L) i (pairIndex (width g) N (digit g d,a))) :
          x ∈ cell c (combine g L) i (digit g d,a))).1
    exact (Finset.mem_filter.mp hp).2
  have := (digit g).injective (unique hin hd)
  rw [← this,he]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
