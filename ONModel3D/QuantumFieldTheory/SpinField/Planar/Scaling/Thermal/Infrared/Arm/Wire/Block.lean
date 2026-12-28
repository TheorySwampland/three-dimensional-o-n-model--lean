module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Scale.Separator
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Annulus
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! A face of the outer cube can be collapsed to a root. The neighbouring
inner sites and the remote point estimates keep their original coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire

open Critical StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response response_comm)
open Ring.Patch (oneRoot fixed tau_eq_fixed)
open Length
open Length.Weak (left mem_left mergedPos center_norm level)
open Exclusion.Wall.Response.Vector

variable {β H : ℝ} {l m N : ℕ} {S : Finset ↥(box N)}

def block (hβ : 0 ≤ β) (S : Finset ↥(box N)) :=
  Ring.identify (freeGraph hβ (box N)) (oneRoot S)

theorem local_graph (hβ : 0 ≤ β) (hl : 1 ≤ l) (hm : 16*l ≤ m) (hs : S ⊆ outside m N) :
    Weak.Local (block hβ S) (mergedPos l N) none ((left l N).image some) l where
  inner := (Weak.merged_local hβ hl N).inner
  outer := root_coord hl N
  step i j he hj := by
    let g := freeGraph hβ (box N)
    obtain ⟨e,he⟩ := Face.lift_jump g (oneRoot S) he
    have hu : ‖(g.left e).val - (g.right e).val‖ = 1 := by
      change ‖e.val.1 - (e.val.1 + Pi.single e.val.2 1)‖ = 1
      rw [norm_sub_rev,add_sub_cancel_left,Pi.norm_single,norm_one]
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Face.root_step hs hl hm hu hj
    · exact Face.root_step hs hl hm ((norm_sub_rev _ _).trans hu) hj

theorem point (h : Scale.Arm H) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hl : 1 ≤ l) (hm : 16*l ≤ m) (hs : S ⊆ outside m N) :
    Weak.Arm (block hβ.1.le S) (mergedPos l N) ((left l N).image some) β H l := by
  intro y hy hy'
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  cases y with
  | none =>
    change ‖Wire.center l‖ ≤ 3*(l:ℝ) at hy'
    rw [center_norm] at hy'
    linarith only [hl',hy']
  | some y =>
    change 5*(l:ℝ) ≤ 4*‖y.val‖ at hy
    change ‖y.val‖ ≤ 3*(l:ℝ) at hy'
    have hgy : y.val ∈ box (3*l) := mem_box_norm.mpr (by push_cast; exact hy')
    have he := Weak.fixed_merged (freeGraph hβ.1.le (box N)) S (left l N) y
    rw [Face.inner_root hs (Cut.box_subset (by omega : 3*l ≤ m-1) hgy)] at he
    refine he.trans (h β hβ l hl N y _ fun i hi => ?_)
    rcases Finset.mem_union.mp hi with hi | hi
    · have hd := norm_le_norm_sub_add y.val i.val
      rw [norm_sub_rev] at hd
      linarith only [hd,hy,mem_box_norm.mp (mem_left.mp hi)]
    exact (Nat.cast_le.mpr (by omega : l ≤ m)).trans (remote_dist hl hm y hgy i (hs hi))

theorem row (h : Scale.Arm H) (hH : 0 < H) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hl : 1 ≤ l) (hm : 16*l ≤ m) (hN : 3*l ≤ N) (hs : S ⊆ outside m N) :
    (∑ y ∈ box (3*l), response (block hβ.1.le S) 1 none (Weak.sample N y)) ≤
      7^3 * (l : ℝ)^3 * (H * level β m) := by
  have he (y : Site) (hy : y ∈ box (3*l)) :
      response (block hβ.1.le S) 1 none (Weak.sample N y) ≤ H * level β m := by
    let z : ↥(box N) := ⟨y,Cut.box_subset hN hy⟩
    have hp : Weak.sample N y = some z := by
      have hx : 0+y ∈ box N := by rw [zero_add]; exact z.property
      rw [Weak.sample,Function.comp_apply,Arrival.place,dite_eq_left hx]
      exact congrArg some (Subtype.ext (zero_add _))
    have hb := h β hβ m (by omega) N z S (fun i hi => remote_dist hl hm z hy i (hs hi))
    rw [← Weak.response_eq_fixed,Face.inner_root (y := z) hs
      (Cut.box_subset (by omega : 3*l ≤ m-1) hy)] at hb
    rw [hp,response_comm]
    exact hb
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc := StatisticalMechanics.Stiffness.Compact.box_card_le 3 hl
  have hh : ((box (3*l)).card : ℝ) ≤ 7^3 * l^3 := by norm_num at hc ⊢; exact hc
  exact mul_le_mul_of_nonneg_right hh (mul_pos hH (Weak.level_pos hβ (by omega))).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire
end
