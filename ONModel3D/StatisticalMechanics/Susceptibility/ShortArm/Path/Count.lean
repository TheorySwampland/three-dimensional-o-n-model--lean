module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Exit
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Definition
import Mathlib.Tactic

/-! Deterministic wall counts before and after revealing the exterior
bonds. Each contact on the newly exposed layer is a distinct additional
vertex of the full open cluster. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm

open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open ShortArm.Flag (Bond hit)

variable {A D : Finset Bond} {R r t : ℕ} {x y : Site}

theorem Flag.hit_cube (hy : r ≤ rad (y-x)) (h : Flag.conn A x y) :
    hit (A ∩ Flag.bonds (Cut.cube x r)) x ((Wire.wall r).image fun z => x + z) := by
  have he (U : Finset Site) : move x U = U.image (fun z => x+z) := by
    rw [move,Finset.map_eq_image]
    rfl
  simpa only [he,Cut.cube] using Flag.hit_local hy h

namespace Cut

open Classical

theorem count_eq (R t : ℕ) (A : Finset Bond) :
    count R t A = (((box t).filter fun x => hit A x (Wire.wall R)).card:ℝ) := by
  simp only [count,Flag.arm,Finset.sum_boole]

theorem count_nonneg (R t : ℕ) (A : Finset Bond) : 0 ≤ count R t A := by
  rw [count_eq]
  exact Nat.cast_nonneg _

theorem count_le (R t : ℕ) (A : Finset Bond) : count R t A ≤ (box t).card := by
  rw [count_eq]
  exact Nat.cast_le.mpr (Finset.card_filter_le ..)

theorem count_mono (R : ℕ) (A : Finset Bond) (h : t ≤ r) : count R t A ≤ count R r A := by
  rw [count_eq,count_eq]
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro u hu
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨mem_box_iff.mpr ((mem_box_iff.mp hm).trans h),hc⟩

theorem count_inner (ht : t ≤ r) (hr : r ≤ R) (A : Finset Bond) :
    count R t A ≤ count r t (A ∩ Flag.bonds (box r)) := by
  rw [count_eq,count_eq]
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro u hu
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr
    ⟨hm,Flag.hit_inner (mem_box_iff.mpr ((mem_box_iff.mp hm).trans ht)) hr hc⟩

theorem count_succ (R r : ℕ) (A : Finset Bond) :
    count R (r+1) A = count R r A + contacts R r A := by
  have he : box (r+1) = box r ∪ Wire.wall (r+1) := by
    ext u
    rw [Finset.mem_union,mem_box_iff,mem_box_iff,Flag.mem_wall]
    omega
  have hd : Disjoint (box r) (Wire.wall (r+1)) := by
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    have := mem_box_iff.mp hu
    have := Flag.mem_wall.mp hv
    omega
  rw [count,count,he,Finset.sum_union hd,contacts]
  simp only [Flag.arm,Finset.sum_boole]

theorem contacts_le (R r : ℕ) (h : D ⊆ A) :
    (contacts R r D : ℝ) ≤ count R (r+1) A - count R r A := by
  rw [count_succ,add_sub_cancel_left]
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro u hu
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hm,Flag.hit_mono h hc⟩

end Cut

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm
