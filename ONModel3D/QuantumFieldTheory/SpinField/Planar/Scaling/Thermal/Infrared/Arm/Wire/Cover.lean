module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Face.Cover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Face.Cover

/-! Split the exterior wire into a fixed family of remote patches, then
use the density at the current temperature on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open Ring.Patch (τ fixed tau_eq_fixed)
open Length
open Length.Weak (left mem_left mergedPos level)
open Exclusion.Wall.Response.Vector
open Pressure (step_mem_box_succ)

variable {β H K M : ℝ} {l m N R L : ℕ}

def signal (hβ : 0 ≤ β) (l R N : ℕ) :=
  τ (freeGraph hβ (box N)) (outside (64*R) N) (left l N)

theorem cover (hβ : 0 ≤ β) (hl : 1 ≤ l) (hr : l ≤ R) (N : ℕ) :
    signal hβ l R N ≤ ∑ j : Face.Index,
      τ (freeGraph hβ (box N)) (Face.piece R N j) (left l N) := by
  let g := freeGraph hβ (box N)
  have hd : Disjoint (left l N) (outside (64*R) N) :=
    Finset.disjoint_left.mpr fun i hi hj =>
      outside_iff.mp hj (Cut.box_subset (by omega : l ≤ 64*R-1) (mem_left.mp hi))
  have hb : Face.belt R N ⊆ outside (64*R) N := by
    intro x hx
    obtain ⟨j,hj⟩ := Face.mem_belt.mp hx
    exact Face.far (hl.trans hr) N j hj
  refine (Face.shrink g hb ?_ ?_).trans (Face.sum g (hd.mono_right hb) (Face.piece R N)
    (fun j _ h => Face.mem_belt.mpr ⟨j,h⟩) (fun _ h => Face.mem_belt.mp h))
  · intro e he he'
    have hy := not_not.mp (mt outside_iff.mpr he')
    have hu := (step_mem_box_succ hy e.val.2).2
    change target e.val - Pi.single e.val.2 1 ∈ box (64*R-1+1) at hu
    rw [target,add_sub_cancel_right] at hu
    exact Face.cover (hl.trans hr) he (Cut.box_subset (by omega : 64*R-1+1 ≤ 65*R) hu)
  · intro e he he'
    have hy := not_not.mp (mt outside_iff.mpr he')
    exact Face.cover (hl.trans hr) he (Cut.box_subset (by omega : 64*R-1+1 ≤ 65*R)
      (step_mem_box_succ hy e.val.2).1)

theorem face {S : Finset ↥(box N)} (h : Scale.Arm H) (hH : 0 < H)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 16 ≤ L) (hc : H^2 * slidingConstant ≤ L)
    (hβ : β ∈ Set.Ioc 0 betaChi) (hl : 1 ≤ l) (hm : 16*l ≤ m) (hN : 3*l ≤ N)
    (hs : S ⊆ outside m N)
    (hp : Weak.OnPeak (block hβ.1.le S) (mergedPos l N) (Weak.sample N) none
      ((left l N).image some) β K M L l) :
    τ (freeGraph hβ.1.le (box N)) S (left l N) ≤
      Weak.bound H K M L * 7^3 * H * (level β m / level β l) := by
  have hu := (local_graph hβ.1.le hl hm hs).select (point h hβ hl hm hs) hp hβ
    hH hK hM hL hc (D := 3*l) le_rfl (Weak.recover_sample hl)
  have hb := hu.trans (mul_le_mul_of_nonneg_left (row h hH hβ hl hm hN hs)
    (Weak.bound_pos _ _ _ _).le)
  have he : τ (freeGraph hβ.1.le (box N)) S (left l N) =
      fixed (block hβ.1.le S) none ((left l N).image some) := tau_eq_fixed ..
  rw [← he, Weak.weight_eq hβ hl] at hb
  rw [← mul_div_assoc,le_div_iff₀ (Weak.level_pos hβ hl)]
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hl : 0 < (l:ℝ)) 3)
  linarith only [hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire
end
