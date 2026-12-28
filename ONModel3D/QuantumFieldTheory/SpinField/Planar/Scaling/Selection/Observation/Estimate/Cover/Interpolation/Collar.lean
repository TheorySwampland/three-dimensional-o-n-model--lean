module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Soft

/-! The support of each translated potential leaves the outer
quarter of the large lattice box empty after three box averages.
This applies both to a single translation and to a relative one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Ward (potential pairPotential)
open Ward.Stream (physical soft word)
open Ward.Blur (triple_eq)

variable {n m H R M r : ℕ} {x : Fin n → Site} {z y w : Site}

theorem collar_room (hh : 8 ≤ H) (hm : 2*m+2 ≤ H) (ho : 8*H ≤ M)
    (hr : 8*R ≤ M) : 2*(R+2)+M/4+m ≤ 3*M/4 := by omega

theorem outside (p : Layout m H M x) (ho : 8*R ≤ M) (hz : z ∈ box (M/4))
    (hy : y ∉ box (3*M/4)) (hw : w ∈ box m) :
    y+w-z ∉ box (2*(R+2)) := by
  have h := collar_room p.wide p.room p.outer ho
  intro ht
  apply hy
  rw [mem_box_norm]
  refine le_trans ?_ (Nat.cast_le.mpr h)
  rw [Nat.cast_add,Nat.cast_add]
  have hn := (norm_le_norm_sub_add (y+w) z).trans
    (add_le_add (mem_box_norm.mp ht) (mem_box_norm.mp hz))
  simpa only [add_sub_cancel_right] using
    (norm_sub_le (y+w) w).trans (add_le_add hn (mem_box_norm.mp hw))

theorem word_outer (b : Spacing) (p : Layout m H M x) (hr : 3*r ≤ m) (i j : Fin 3) :
    ∀ y ∉ box (3*M/4), physical b (soft r (word b H x)) i j y = 0 := by
  intro y hy
  rw [physical]
  refine mul_eq_zero_of_right _ (triple_eq hr fun w hw => ?_)
  rw [Ward.Stream.word]
  refine sum_eq_zero fun k _ => ?_
  rw [potential,Contact.flux,Contact.cut_zero (by omega : 0 < H+2)
    (outside p p.outer (p.center k) hy hw),zero_mul,mul_zero]

theorem pair_outer {x : Fin 2 → Site} (b : Spacing) (p : Layout m H M x)
    (ho : 8*R ≤ M) (hr : 3*r ≤ m) (i j : Fin 3) :
    ∀ y ∉ box (3*M/4), physical b (soft r (pairPotential b R H x)) i j y = 0 := by
  intro y hy
  rw [physical]
  refine mul_eq_zero_of_right _ (triple_eq hr fun w hw => ?_)
  have h (k) := outside p p.outer (p.center k) hy hw
  rw [pairPotential]
  split
  · change potential b R (x 0) i j (y+w) +
      ∑ k, potential b H (x k-x 0) i j (y+w-x 0) = 0
    rw [potential,Contact.flux,Contact.cut_zero (by omega : 0 < R+2)
      (outside p ho (p.center 0) hy hw),zero_mul,mul_zero,zero_add]
    refine sum_eq_zero fun k _ => ?_
    rw [potential,Contact.flux,sub_sub_sub_cancel_right,
      Contact.cut_zero (by omega : 0 < H+2) (h k),zero_mul,mul_zero]
  refine sum_eq_zero fun k _ => ?_
  rw [potential,Contact.flux,Contact.cut_zero (by omega : 0 < H+2) (h k),zero_mul,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
