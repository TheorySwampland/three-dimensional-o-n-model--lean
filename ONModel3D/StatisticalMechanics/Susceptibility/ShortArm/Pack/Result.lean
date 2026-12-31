module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pack.Family
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Count
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Draw
import Mathlib.Tactic

/-! A large wall count forces a disjoint family of successful internal
tests. This is a pointwise inequality for the original open bonds. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pack

open Finset
open PhaseDiagram.Decay.Radial (rad rad_add_le mem_box_iff)
open ShortArm.Flag (Bond hit)

variable {n r : ℕ} {x : Site} {A : Finset Bond}

theorem localArm_eq_one (h : n ≤ r) (hx : x ∈ box (r-n))
    (ha : hit A x (Wire.wall r)) : localArm n x A = 1 := by
  obtain ⟨y,hy,hxy⟩ := ha
  have hd : n ≤ rad (y-x) := by
    have ht := rad_add_le (y-x) x
    rw [sub_add_cancel,Flag.mem_wall.mp hy] at ht
    have := mem_box_iff.mp hx
    omega
  unfold localArm Flag.arm
  apply ite_eq_left
  rw [move,map_eq_image]
  exact Flag.hit_cube hd hxy

theorem trials_nonneg (n : ℕ) (X : Finset Site) (A : Finset Bond) :
    0 ≤ trials n X A :=
  prod_nonneg fun _ _ => Flag.arm_nonneg ..

theorem bad_le (h : n ≤ r) (k : ℕ) (A : Finset Bond) :
    bad n r k A ≤ big n r (k+1) A := by
  classical
  unfold bad big
  split
  next hcount =>
    rw [Cut.count_eq,Nat.cast_lt] at hcount
    obtain ⟨X,hX,hcard,hapart⟩ := select hcount
    have hm : X ∈ family n (r-n) (k+1) :=
      mem_family.mpr ⟨⟨hX.trans (filter_subset ..),hcard⟩,hapart⟩
    have he : trials n X A = 1 := prod_eq_one fun x hx =>
      localArm_eq_one h (mem_filter.mp (hX hx)).1 (mem_filter.mp (hX hx)).2
    exact he.ge.trans (single_le_sum (fun U _ => trials_nonneg n U A) hm)
  exact sum_nonneg fun U _ => trials_nonneg n U A

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pack
