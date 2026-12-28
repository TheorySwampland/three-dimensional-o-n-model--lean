module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Cut

/-! # Rigid and exterior regions of the lattice velocity -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep
open Stress.Fixed.Construction.Displacement (step_mem negative_mem step_self step_other origin_mem)

open Discrete.Cover (Layout cut cut_one box_le)

variable {n m H M : ℕ} {x : Fin n → Site} {y : Site}

theorem flow_near (a : Spacing) (h : Layout m H M x) {i : Fin n}
    (hy : y-x i ∈ box (H+1)) (j : Fin 3) :
    flow a H x j y = a.val * (x i j : ℝ) := by
  rw [flow, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), local_near a hy]
  intro k _ hk
  apply local_far
  intro hs
  have hu : dist (x k) (x i) ≤ (↑(2*(H+2)+1 : ℕ):ℝ) + ↑(H+1 : ℕ) := by
    refine (dist_triangle (x k) y (x i)).trans (add_le_add ?_ ?_)
    · rw [dist_comm,dist_eq_norm]
      exact mem_box_norm.mp hs
    rw [dist_eq_norm]
    exact mem_box_norm.mp hy
  have hH : (8:ℝ) ≤ H := by exact_mod_cast h.wide
  push_cast at hu
  linarith only [hu,h.apart k i hk,hH]

theorem flow_far (a : Spacing) (h : Layout m H M x)
    (hy : y ∉ box (M-2)) (j : Fin 3) : flow a H x j y = 0 := by
  rw [flow]
  refine Finset.sum_eq_zero fun i _ => local_far a ?_ j
  intro hs
  have he : 2*(H+2)+1 + M/4 ≤ M-2 := by have := h.wide; have := h.outer; omega
  exact hy (box_le he (by simpa only [sub_add_cancel] using Construction.Displacement.add_mem hs (h.center i)))

theorem flow_zero (a : Spacing) (h : Layout m H M x)
    (hy : y ∉ box M) (j : Fin 3) : flow a H x j y = 0 :=
  flow_far a h (fun hy' => hy (box_le (Nat.sub_le _ _) hy')) j

theorem flow_center (a : Spacing) (h : Layout m H M x) (i : Fin n) (j : Fin 3) :
    flow a H x j (x i) = a.val * (x i j : ℝ) := by
  exact flow_near a h (by rw [sub_self]; exact origin_mem _) j

theorem flow_flat (a : Spacing) (h : Layout m H M x)
    (hy : cut m M x y ≠ 1) (i j : Fin 3) :
    delta i (flow a H x j) y = 0 := by
  change flow a H x j (y + axisStep i) - flow a H x j (y - axisStep i) = 0
  by_cases ho : y ∈ box M
  · have he : ∃ k, y - x k ∈ box (2*m) := by
      by_contra! hn
      exact hy (cut_one h.positive h.pos ho hn)
    obtain ⟨k,hk⟩ := he
    have hu : 2*m+1 ≤ H+1 := by have := h.room; omega
    have hp : y+axisStep i-x k ∈ box (H+1) := by
      rw [show y+axisStep i-x k = y-x k+axisStep i by abel]
      exact box_le hu (Construction.Displacement.add_mem hk (step_mem i))
    have hm : y-axisStep i-x k ∈ box (H+1) := by
      rw [show y-axisStep i-x k = y-x k+ -axisStep i by abel]
      exact box_le hu (Construction.Displacement.add_mem hk (negative_mem i))
    rw [flow_near a h hp,flow_near a h hm,sub_self]
  have hM : M-2+1 ≤ M := by have := h.pos; omega
  have hp : y+axisStep i ∉ box (M-2) := fun he =>
    ho (box_le hM (by simpa only [add_neg_cancel_right] using
      Construction.Displacement.add_mem he (negative_mem i)))
  have hm : y-axisStep i ∉ box (M-2) := fun he =>
    ho (box_le hM (by simpa only [sub_add_cancel] using
      Construction.Displacement.add_mem he (step_mem i)))
  rw [flow_far a h hp,flow_far a h hm,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
