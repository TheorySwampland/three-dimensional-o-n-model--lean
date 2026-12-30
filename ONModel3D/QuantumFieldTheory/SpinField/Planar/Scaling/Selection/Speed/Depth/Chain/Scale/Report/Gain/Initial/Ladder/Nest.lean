module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Moved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Separation
import Mathlib.Tactic.Linarith

/-! Wide cells made of narrow cells. The open part of a wide neighborhood
is a set of narrow cells, the near letters of the wide report are one
word of the narrow report, and both give the same law of the open spins. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Posterior (likelihood conditioned_eq_of_likelihood)
open Block (tile region ball center width index pinned pinsets)
open Carrier (resample)
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (combine width_combine child child_subset index_iff offset group grouped
  grouped_mass)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Sensor (rows LocalWord pad)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c v : Site} {l g n : ℕ}

theorem center_wide (c : Site) (l g : ℕ) (v : Site) :
    center c l (width g • v) = center c (combine g l) v := by
  unfold center
  rw [width_combine,mul_smul]

theorem child_offset (j : Site) : child g (index 0 g j) (offset g j) = j := add_sub_cancel _ _

theorem index_wide (x : Site) : index c (combine g l) x =
    v + index 0 g (index (center c l (width g • v)) l x) := by
  let j := index (center c l (width g • v)) l x
  have hx : x ∈ tile (center c l (width g • v)) l (child g (index 0 g j) (offset g j)) := by
    rw [child_offset]
    exact Block.index_mem _ _ _
  have h := child_subset (center c l (width g • v)) l g (index 0 g j) (offset g j) hx
  rw [center_wide,tile_shift] at h
  exact Block.mem_tile.mp h

/-- The narrow cells of the wide neighborhood off the pinned wide cells. -/
@[expose] def opened (v : Site) (g : ℕ) (J : Finset Site) : Finset Site :=
  (box (combine 3 g)).filter fun j => v + index 0 g j ∉ J

theorem opened_region (J : Finset Site) :
    ball c (combine g l) v 3 \ region c (combine g l) J =
      region (center c l (width g • v)) l (opened v g J) := by
  ext x
  rw [Block.free_eq,Block.mem_region,Block.mem_region,index_wide (v := v) (g := g) (l := l) x,
    Finset.mem_sdiff,opened,Finset.mem_filter,mem_move,index_iff]

/-- The cells of the near letters. -/
def nearRow (h : ∀ i ∈ move v (box 3), i ∈ box n) : ↥(box 3) ≃ ↥(rows n v) where
  toFun i := ⟨⟨v+i.val,h _ ((mem_move v i.val).mpr i.property)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_move v i.val).mpr i.property⟩⟩
  invFun j := ⟨-v+j.val.val,(mem_move v _).mp (by
    rw [add_neg_cancel_left]
    exact (Finset.mem_filter.mp j.property).2)⟩
  left_inv i := Subtype.ext (neg_add_cancel_left v i.val)
  right_inv j := Subtype.ext (Subtype.ext (add_neg_cancel_left v j.val.val))

/-- The near wide letters as one narrow word around the wide cell. -/
def nearWord (h : ∀ i ∈ move v (box 3), i ∈ box n) :
    LocalWord (Word A g) n v ≃ Word A (combine 3 g) :=
  ((nearRow h).symm.arrowCongr (Equiv.refl (Word A g))).trans (group A 3 g).symm

omit [Fintype A] in
theorem group_nearWord (h : ∀ i ∈ move v (box 3), i ∈ box n) (w : LocalWord (Word A g) n v) :
    group A 3 g (nearWord h w) = fun i => w (nearRow h i) := by
  unfold nearWord
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

variable (P : Sensor A c l)

private theorem near_letter (z : Word A g) (i : Site) (σ : Ω) :
    ((grouped (moved P (width g • v)) g).read σ i).mass z =
      ((grouped P g).read σ (v+i)).mass z := by
  have he (d : ↥(box g)) : width g • v + child g i d = child g (v+i) d := by
    unfold child
    rw [smul_add,add_assoc]
  change (∏ d, (P.read σ (width g • v + child g i d)).mass (z d)) =
    ∏ d, (P.read σ (child g (v+i) d)).mass (z d)
  simp only [he]

theorem nearWord_weight (h : ∀ i ∈ move v (box 3), i ∈ box n) (a : Word A g)
    (w : LocalWord (Word A g) n v) (σ : Ω) :
    likelihood ((grouped P g).restricted (pad a w) v) 0 σ =
      (moved P (width g • v)).weight (nearWord h w) σ := by
  have hs := Recovery.Letter.Sensor.likelihood_slice (grouped P g) (v := v) a w σ
  have hz := group_nearWord h w
  have hg := grouped_mass (moved P (width g • v)) σ (nearWord h w)
  rw [hz] at hg
  refine hs.trans (Eq.trans ?_ hg)
  have hp := Fintype.prod_equiv (nearRow h)
    (fun i : ↥(box 3) => ((grouped (moved P (width g • v)) g).read σ i.val).mass (w (nearRow h i)))
    (fun j : ↥(rows n v) => ((grouped P g).read σ j.val.val).mass (w j))
    fun i => near_letter P (w (nearRow h i)) i.val σ
  exact hp.symm

theorem pinned_resample (h : ∀ i ∈ move v (box 3), i ∈ box n) (a : Word A g)
    (w : LocalWord (Word A g) n v) (J : Finset Site) (σ : Ω) :
    pinned c (combine g l) ((grouped P g).restricted (pad a w) v)
        ((grouped P g).restricted_measurable (pad a w) v) 0 v J σ =
      resample (moved P (width g • v)) (nearWord h w) (opened v g J) σ := by
  unfold pinned
  rw [opened_region]
  refine conditioned_eq_of_likelihood _ _ _ _
    ((moved P (width g • v)).measurable_code (nearWord h w)) 0 _ σ one_pos fun η => ?_
  rw [one_mul,nearWord_weight P h a w]
  exact ((moved P (width g • v)).likelihood _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
