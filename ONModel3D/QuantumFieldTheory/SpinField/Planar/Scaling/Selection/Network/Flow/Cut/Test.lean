module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Synthesis
import Mathlib.Tactic.Positivity

/-! An unshifted scalar reading controls the Hilbert norm of each probe uniformly near the reference point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped Topology InnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weighted_le {p : ι → E} (w : ι → ℝ) {M : ι → ℝ} (hM : ∀ j, ‖p j‖ ≤ M j) :
    ‖weighted p w‖ ≤ ∑ j, |w j| * M j := by
  have hm (j) := (norm_nonneg _).trans (hM j)
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (hm j)) fun x => ?_
  rw [weighted_apply,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul,norm_mul,Real.norm_eq_abs (w j),mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)) (norm_le_pi_norm x j)
    (norm_nonneg _) (mul_nonneg (abs_nonneg _) (hm j))

variable {I : Type*} {l : Filter I} {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

theorem norm_of_pair {x : ∀ i, H i} {z : E}
    (h : Tendsto (fun i => ⟪x i,x i⟫_ℝ) l (𝓝 ⟪z,z⟫_ℝ)) :
    Tendsto (fun i => ‖x i‖) l (𝓝 ‖z‖) := by
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using h.sqrt

theorem weighted_uniform {p : ∀ i, ι → H i} {z : ι → E}
    (h : ∀ j, Tendsto (fun i => ⟪p i j,p i j⟫_ℝ) l (𝓝 ⟪z j,z j⟫_ℝ)) (w : ι → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, ‖weighted (p i) w‖ ≤ M := by
  refine ⟨∑ j, |w j| * (‖z j‖+1),Finset.sum_nonneg (fun j _ => by positivity),?_⟩
  have ht : ∀ᶠ i in l, ∀ j, ‖p i j‖ < ‖z j‖ + 1 :=
    eventually_all.mpr fun j => (norm_of_pair (h j)).eventually (gt_mem_nhds (lt_add_one _))
  exact ht.mono fun _ hi => weighted_le w (fun j => (hi j).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
