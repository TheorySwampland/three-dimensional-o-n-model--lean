module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Outward
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! The one-root graph obtained by identifying a subset of the exterior
of the open outer cube. The local field test retains every bond in
a triple cube around the inner endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Ring.Patch (oneRoot fixed tau_eq_fixed)
open Length
open Length.Weak (left mem_left mergedPos center_norm)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {l m N : ℕ} {H : ℝ}

namespace Face

variable {S : Finset ↥(box N)}

def block (S : Finset ↥(box N)) :=
  Ring.identify (freeGraph betaChi_pos.le (box N)) (oneRoot S)

theorem inner_root (hs : S ⊆ outside m N) {y : ↥(box N)} (hy : y.val ∈ box (m-1)) :
    oneRoot S y = some y := by
  rw [oneRoot,ite_eq_right (show y ∉ S from fun h => outside_iff.mp (hs h) hy)]

end Face

def graph (m N : ℕ) :=
  Ring.identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside m N))

theorem inner_root {y : ↥(box N)} (hy : y.val ∈ box (m-1)) :
    oneRoot (outside m N) y = some y :=
  Face.inner_root (Finset.Subset.refl (outside m N)) hy

theorem root_coord (hl : 1 ≤ l) (N : ℕ) : mergedPos l N none ∉ box (3*l) :=
  (Weak.merged_local betaChi_pos.le hl N).outer

namespace Face

variable {S : Finset ↥(box N)}

private theorem root_step (hs : S ⊆ outside m N) (hl : 1 ≤ l) (hm : 16*l ≤ m)
    {i j : ↥(box N)} (hij : ‖i.val - j.val‖ = 1)
    (hj : mergedPos l N (oneRoot S j) ∈ box (2*l)) :
    ‖mergedPos l N (oneRoot S i) -
      mergedPos l N (oneRoot S j)‖ = 1 := by
  have hu : j.val ∈ box (2*l) := by
    by_cases h : j ∈ S
    · rw [oneRoot,ite_eq_left h] at hj
      exact (root_coord hl N (Cut.box_subset (by omega : 2*l ≤ 3*l) hj)).elim
    · rwa [oneRoot,ite_eq_right h] at hj
  have hi : i.val ∈ box (3*l) := by
    have h₁ := mem_box_norm.mp hu
    rw [mem_box_norm]
    push_cast at h₁ ⊢
    linarith only [norm_le_norm_sub_add i.val j.val,hij,h₁,
      show (1:ℝ) ≤ l from by exact_mod_cast hl]
  rw [inner_root hs (Cut.box_subset (by omega : 3*l ≤ m-1) hi),
    inner_root hs (Cut.box_subset (by omega : 2*l ≤ m-1) hu)]
  exact hij

private theorem lift_jump {X I E : Type} [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph X E) (π : X → I) {i j : I}
    (h : (Ring.identify g π).jump i j ≠ 0) :
    ∃ e, (π (g.left e) = i ∧ π (g.right e) = j) ∨
      (π (g.right e) = i ∧ π (g.left e) = j) := by
  obtain ⟨⟨e,d⟩,_,hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hd
  · rename_i he
    refine ⟨e, ?_⟩
    cases d
    · exact .inl he
    · exact .inr he
  · exact (hd rfl).elim

private theorem step_pair {i j : Option ↥(box N)} (h : (block S).jump i j ≠ 0) :
    ∃ x y : ↥(box N), oneRoot S x = i ∧ oneRoot S y = j ∧
      ‖x.val-y.val‖ = 1 := by
  let g := freeGraph betaChi_pos.le (box N)
  obtain ⟨e,he⟩ := lift_jump g (oneRoot S) h
  have hu : ‖(g.left e).val - (g.right e).val‖ = 1 := by
    change ‖e.val.1 - (e.val.1 + Pi.single e.val.2 1)‖ = 1
    rw [norm_sub_rev,add_sub_cancel_left,Pi.norm_single,norm_one]
  rcases he with h | h
  · exact ⟨g.left e,g.right e,h.1,h.2,hu⟩
  · exact ⟨g.right e,g.left e,h.1,h.2,(norm_sub_rev _ _).trans hu⟩

theorem local_graph (hl : 1 ≤ l) (hm : 16*l ≤ m) (hs : S ⊆ outside m N) :
    Weak.Local (block S) (mergedPos l N) none ((left l N).image some) l where
  inner := (Weak.merged_local betaChi_pos.le hl N).inner
  outer := root_coord hl N
  step i j he hj := by
    obtain ⟨x,y,rfl,rfl,hxy⟩ := step_pair he
    exact root_step (i := x) (j := y) hs hl hm hxy hj

end Face

theorem local_graph (hl : 1 ≤ l) (hm : 16*l ≤ m) (N : ℕ) :
    Weak.Local (graph m N) (mergedPos l N) none ((left l N).image some) l :=
  Face.local_graph hl hm (Finset.Subset.refl (outside m N))

def Remote (H : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ N : ℕ, ∀ x : ↥(box N), ∀ S : Finset ↥(box N),
    (∀ i ∈ S, (r:ℝ) ≤ 4 * ‖i.val-x.val‖) →
      fixed (freeGraph betaChi_pos.le (box N)) x S ≤ H * Weak.level betaChi r

theorem remote (ht : Current.BoundedTwist) : ∃ H : ℝ, 1 ≤ H ∧ Remote H := by
  obtain ⟨C,hC,h⟩ := Weak.remote_of_boundedTwist ht
  exact ⟨C,hC,h betaChi ⟨betaChi_pos,le_rfl⟩⟩

theorem remote_dist (hl : 1 ≤ l) (hm : 16*l ≤ m) (x : ↥(box N)) (hx : x.val ∈ box (3*l))
    (i : ↥(box N)) (hi : i ∈ outside m N) : (m:ℝ) ≤ 4 * ‖i.val - x.val‖ := by
  have h₁ : (16:ℝ) * l ≤ m := by exact_mod_cast hm
  have h₂ : (1:ℝ) ≤ l := by exact_mod_cast hl
  have h₃ := lt_of_not_ge (fun hu => outside_iff.mp hi (mem_box_norm.mpr hu))
  have h₄ := mem_box_norm.mp hx
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h₃
  push_cast at h₄
  linarith only [h₁,h₂,h₃,h₄,norm_le_norm_sub_add i.val x.val]

namespace Face

variable {S : Finset ↥(box N)}

theorem arm (h : Remote H) (hl : 1 ≤ l) (hm : 16*l ≤ m) (hs : S ⊆ outside m N) :
    Weak.Arm (block S) (mergedPos l N) ((left l N).image some) betaChi H l := by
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
    have he := Weak.fixed_merged (freeGraph betaChi_pos.le (box N)) S (left l N) y
    rw [inner_root hs (Cut.box_subset (by omega : 3*l ≤ m-1) hgy)] at he
    refine he.trans (h l hl N y _ fun i hi => ?_)
    rcases Finset.mem_union.mp hi with hi | hi
    · have hd := norm_le_norm_sub_add y.val i.val
      rw [norm_sub_rev] at hd
      linarith only [hd,hy,mem_box_norm.mp (mem_left.mp hi)]
    exact (Nat.cast_le.mpr (by omega : l ≤ m)).trans (remote_dist hl hm y hgy i (hs hi))

theorem row (h : Remote H) (hH : 0 < H)
    (hl : 1 ≤ l) (hm : 16*l ≤ m) (hN : 3*l ≤ N) (hs : S ⊆ outside m N) :
    (∑ y ∈ box (3*l), response (block S) 1 none (Weak.sample N y)) ≤
      7^3 * (l : ℝ)^3 * (H * Weak.level betaChi m) := by
  have he (y : Site) (hy : y ∈ box (3*l)) :
      response (block S) 1 none (Weak.sample N y) ≤ H * Weak.level betaChi m := by
    let z : ↥(box N) := ⟨y,Cut.box_subset hN hy⟩
    have hp : Weak.sample N y = some z := by
      have hx : 0+y ∈ box N := by rw [zero_add]; exact z.property
      rw [Weak.sample,Function.comp_apply,Arrival.place,dite_eq_left hx]
      exact congrArg some (Subtype.ext (zero_add _))
    have hb := h m (by omega) N z S (fun i hi => remote_dist hl hm z hy i (hs hi))
    rw [← Weak.response_eq_fixed,inner_root (y := z) hs (Cut.box_subset (by omega : 3*l ≤ m-1) hy)] at hb
    rw [hp,response_comm]
    exact hb
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc := StatisticalMechanics.Stiffness.Compact.box_card_le 3 hl
  have hh : ((box (3*l)).card : ℝ) ≤ 7^3 * l^3 := by norm_num at hc ⊢; exact hc
  exact mul_le_mul_of_nonneg_right hh
    (mul_pos hH (Weak.level_pos ⟨betaChi_pos,le_rfl⟩ (by omega))).le

end Face

theorem Remote.arm (h : Remote H) (hl : 1 ≤ l) (hm : 16*l ≤ m) (N : ℕ) :
    Weak.Arm (graph m N) (mergedPos l N) ((left l N).image some) betaChi H l :=
  Face.arm h hl hm (Finset.Subset.refl (outside m N))

theorem Remote.row (h : Remote H) (hH : 0 < H)
    (hl : 1 ≤ l) (hm : 16*l ≤ m) (hN : 3*l ≤ N) :
    (∑ y ∈ box (3*l), response (graph m N) 1 none (Weak.sample N y)) ≤
      7^3 * (l : ℝ)^3 * (H * Weak.level betaChi m) :=
  Face.row h hH hl hm hN (Finset.Subset.refl (outside m N))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
