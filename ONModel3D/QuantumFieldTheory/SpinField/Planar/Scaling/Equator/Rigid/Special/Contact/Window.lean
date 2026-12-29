module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Pattern

/-! # The lattice window is one wherever the strain is active

Each deleted ball lies within a constant velocity neighborhood.
All field samples at both ends of the exterior stencil vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian QFTInfra.Foundation Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw moment vector diff)
open Discrete.Cover (Layout box_le shift_plus shift_minus)
open Ward.Detector (point)
open Trace (Motion)
open Stress.Fixed.Construction.Displacement renaming step → axis

variable {n d r H m L M : ℕ} {x : Fin n → Site} {y z : Site}

private theorem inside (hc : ∀ i, x i ∈ box (L/4)) (hL : 16*H ≤ L)
    {i : Fin n} (hy : y - x i ∈ box H) : y ∈ box L := by
  have hu := Displacement.add_mem hy (hc i)
  rw [sub_add_cancel] at hu
  exact box_le (by omega) hu

theorem mask_far (p : Layout d H M x) (hm : 1 ≤ m) (hw : 2*m+2 ≤ H/4)
    (hc : ∀ i, x i ∈ box (L/4)) (hL : 16*H ≤ L) (hy : y ∉ box (2*L)) :
    mask L m x y = 0 := by
  have h : ∀ k, y-x k ∉ box (2*m) := fun k hk =>
    hy (box_le (by omega : L ≤ 2*L) (inside hc hL (i := k) (box_le (by omega) hk)))
  have hl : 0 < L := by have := p.wide; omega
  simp [mask,Contact.cut_zero hl hy,fun k => Contact.cut_zero hm (h k)]

theorem mask_finite (p : Layout d H M x) (hm : 1 ≤ m) (hw : 2*m+2 ≤ H/4)
    (hc : ∀ i, x i ∈ box (L/4)) (hL : 16*H ≤ L) :
    (Function.support (mask L m x)).Finite :=
  (box (2*L)).finite_toSet.subset fun _ hy =>
    by_contra fun hf => hy (mask_far p hm hw hc hL hf)

theorem mask_near (p : Layout d H M x) (hm : 1 ≤ m) (hw : 2*m+2 ≤ H/4)
    (hc : ∀ i, x i ∈ box (L/4)) (hL : 16*H ≤ L) {k : Fin n}
    (hy : y-x k ∈ box (2*m)) : mask L m x y = 1 - Contact.cut m (y-x k) := by
  have h := p.wide
  have he := box_le (by omega : 2*m ≤ H) hy
  rw [mask,Contact.cut_one (by omega : 0 < L) (inside hc hL he),
    Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  intro i _ hi
  exact Contact.cut_zero hm fun hu =>
    hi (p.unique (box_le (by omega : 2*m ≤ H+1) hu) (box_le (Nat.le_succ H) he))

theorem flow_off (p : Layout d H M x) (hr : 3*r ≤ d)
    (hc : ∀ i, x i ∈ box (L/4)) (hL : 16*H ≤ L)
    (v : Fin n → Point 2) (hy : y ∉ box (L-2)) (j : Fin 3) :
    flow H r x v j y = 0 := by
  refine flow_far p hr v y (fun k hk => hy ?_) j
  have hu := Displacement.add_mem hk (hc k)
  rw [sub_add_cancel] at hu
  exact box_le (by have := p.wide; omega) hu

theorem flat_mask (p : Layout d H M x) (hr : 3*r ≤ d) (hm : 1 ≤ m)
    (hw : 2*m+2 ≤ H/4) (hc : ∀ i, x i ∈ box (L/4)) (hL : 16*H ≤ L)
    (v : Fin n → Point 2) (a : Spacing) (hy : mask L m x y ≠ 1) (i j : Fin 3) :
    diff a i (flow H r x v j) y = 0 := by
  rw [diff]
  by_cases he : ∃ k, y-x k ∈ box (2*m)
  · obtain ⟨k,hk⟩ := he
    rw [flow_near p hr v k _ (box_le (by omega) (shift_plus hk i)),
      flow_near p hr v k _ (box_le (by omega) (shift_minus hk i)),sub_self,mul_zero]
  push Not at he
  have hl : 0 < L := by have := p.wide; omega
  have ht : y ∉ box L := by
    intro h
    exact hy (by simp [mask,Contact.cut_one hl h,fun k => Contact.cut_zero hm (he k)])
  have hp : y + axis i ∉ box (L-2) := by
    intro h
    have := Displacement.add_mem h (Displacement.negative_mem i)
    rw [add_neg_cancel_right] at this
    exact ht (box_le (by omega) this)
  have hn : y - axis i ∉ box (L-2) := by
    intro h
    have := Displacement.add_mem h (Displacement.step_mem i)
    rw [sub_add_cancel] at this
    exact ht (box_le (by omega) this)
  rw [flow_off p hr hc hL v hp j,flow_off p hr hc hL v hn j,sub_self,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
