module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Velocity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! For close reference points translate the first center on the large
radius, then translate only the relative displacement on the small one.
The two curls still give the exact prescribed velocity at each leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical
open Ward (flow localFlow)

def pairFlow (a : Spacing) (R H : ℕ) (x : Fin 2 → Site) (j : Fin 3) (y : Site) :=
  if dist (x 1) (x 0) ≤ (R:ℝ)/2 then
    localFlow a R (x 0) j y + flow a H (fun i => x i - x 0) j (y - x 0)
  else flow a H x j y

variable {x : Fin 2 → Site} {y : Site} {m R H M : ℕ}

theorem pair_distance (x : Fin 2 → Site) (i : Fin 2) : ‖x i - x 0‖ ≤ dist (x 1) (x 0) := by
  fin_cases i
  · change ‖x 0 - x 0‖ ≤ _
    rw [sub_self,norm_zero]
    exact dist_nonneg
  · exact (dist_eq_norm _ _).symm.le

theorem Layout.relative (p : Layout m H M x) (ho : 8*R ≤ M)
    (hd : dist (x 1) (x 0) ≤ (R:ℝ)/2) :
    Layout m H M (fun i => x i - x 0) := by
  refine ⟨p.positive,p.room,p.wide,p.outer,fun i => mem_box_norm.mpr ?_,?_⟩
  · have hr : R ≤ M/4 := by omega
    exact (pair_distance x i).trans (hd.trans ((half_le_self (Nat.cast_nonneg R)).trans
      (Nat.cast_le.mpr hr)))
  · intro i j hij
    simp only [dist_eq_norm,sub_sub_sub_cancel_right]
    simpa only [dist_eq_norm] using p.apart i j hij

theorem pairFlow_near (a : Spacing) (p : Layout m H M x) (ho : 8*R ≤ M)
    (_hr : H ≤ R) (hp : H ≤ ⌊dist (x 1) (x 0) / 8⌋₊) {i : Fin 2}
    (hy : y - x i ∈ box (H+1)) (j : Fin 3) :
    pairFlow a R H x j y = a.val * (x i j : ℝ) := by
  rw [pairFlow]
  split
  case isFalse => exact Ward.flow_near a p hy j
  case isTrue hd =>
    have hu : (H:ℝ) ≤ dist (x 1) (x 0) / 8 :=
      (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))
    have hl : y - x 0 ∈ box (R+1) := by
      have h := (norm_add_le (y - x i) (x i - x 0)).trans
        (add_le_add (mem_box_norm.mp hy) (pair_distance x i))
      rw [sub_add_sub_cancel] at h
      rw [mem_box_norm]
      push_cast at h ⊢
      linarith only [h,hu,hd]
    have he : y - x 0 - (x i - x 0) ∈ box (H+1) := by
      rw [sub_sub_sub_cancel_right]
      exact hy
    rw [Ward.local_near a hl,Ward.flow_near a (p.relative ho hd) he,
      Pi.sub_apply,Int.cast_sub,mul_sub,add_sub_cancel]

theorem pairFlow_far (a : Spacing) (p : Layout m H M x) (ho : 8*R ≤ M)
    (hr : H ≤ R) (hy : y ∉ box (M-2)) (j : Fin 3) :
    pairFlow a R H x j y = 0 := by
  have hf (r : ℕ) (h : r ≤ R) (i : Fin 2) : y - x i ∉ box (2*(r+2)+1) := by
    intro hz
    have ht : 2*(r+2)+1 + M/4 ≤ M-2 := by have := p.wide; omega
    exact hy (box_le ht (by simpa only [sub_add_cancel] using
      Stress.Fixed.Construction.Displacement.add_mem hz (p.center i)))
  rw [pairFlow]
  split
  · rw [Ward.local_far a (hf R le_rfl 0),zero_add,flow]
    refine Finset.sum_eq_zero fun i _ => Ward.local_far a ?_ j
    rw [sub_sub_sub_cancel_right]
    exact hf H hr i
  exact Ward.flow_far a p hy j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end
