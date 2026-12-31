module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Choice
import Mathlib.Tactic

/-! The bad vertices exclude at most one shell each around any fixed
center. They also exclude fewer than H values of any given coordinate.
The latter observation gives a whole good plane for the connecting path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry

open Finset
open PhaseDiagram.Decay.Radial (rad rad_add_le rad_eq_zero mem_box_iff)

def Sparse (H : ℕ) (x : Site → ℝ) (a : ℝ) : Prop :=
  ((box (5*H)).filter fun u => x u < a).card < H

variable {H : ℕ} {x : Site → ℝ} {a : ℝ} {u z : Site}

theorem shell_inside (hH : 0 < H) (hz : rad z ≤ 1)
    (hu : u ∈ shell (radius H x)) : z + u ∈ box (5*H) := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp (radius_mem H x)
  have he := (mem_shell (hH.trans_le hl)).mp hu
  exact mem_box_iff.mpr ((rad_add_le z u).trans (by omega))

theorem Sparse.shift_good (hb : Sparse H x a) (hH : 0 < H) (hz : rad z ≤ 1)
    (hu : u ∈ shell (radius H (fun y => x (z+y)))) : a ≤ x (z+u) := by
  let bad := (box (5*H)).filter fun y => x y < a
  have hc : (bad.image (fun y => rad (y-z))).card < (Icc H (2*H)).card := by
    rw [Nat.card_Icc]
    exact (lt_of_le_of_lt card_image_le hb).trans_le (by omega)
  obtain ⟨n,hn,hn'⟩ := exists_mem_notMem_of_card_lt_card hc
  have hn₀ := hH.trans_le (mem_Icc.mp hn).1
  refine le_trans ?_ (score_le (fun y => x (z+y)) hu)
  refine le_trans ?_ (score_le_best _ hn)
  refine le_score hn₀ fun v hv => ?_
  have he := (mem_shell hn₀).mp hv
  have ht := (mem_Icc.mp hn).2
  have hm : z+v ∈ box (5*H) :=
    mem_box_iff.mpr ((rad_add_le z v).trans (by omega))
  by_contra! h
  exact hn' (mem_image.mpr ⟨z+v,mem_filter.mpr ⟨hm,h⟩,by rw [add_sub_cancel_left,he]⟩)

theorem Sparse.shell_good (hb : Sparse H x a) (hH : 0 < H)
    (hu : u ∈ shell (radius H x)) : a ≤ x u := by
  simpa only [zero_add] using hb.shift_good (u := u) (z := 0) hH
    (by rw [rad_eq_zero.mpr rfl]; decide) (by simpa only [zero_add] using hu)

theorem Sparse.rep_good (hb : Sparse H x a) (hH : 0 < H) : a ≤ x (rep H x) :=
  hb.shell_good hH (rep_mem hH)

theorem Sparse.plane (hb : Sparse H x a) (k : Fin 3) :
    ∃ m < H, ∀ u ∈ box (5*H), u k = (m:ℤ) → a ≤ x u := by
  let bad := (box (5*H)).filter fun y => x y < a
  have hc : (bad.image (fun y => (y k).natAbs)).card < (range H).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le hb
  obtain ⟨m,hm,hm'⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨m,mem_range.mp hm,fun u hu he => ?_⟩
  by_contra! h
  exact hm' (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩,by simp [he]⟩)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry
end
