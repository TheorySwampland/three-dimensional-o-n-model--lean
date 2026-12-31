module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Activity
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic.Positivity

/-! Remove exactly one absolute charge from every retained input.
A zero charge forces the whole letter vector to vanish and needs
no exceptional term in the expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition

open Finset Activity
open scoped Classical

variable {A G : Type} [Fintype A] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (d : A → G)

def normalize (d : A → G) := (size d)⁻¹ • d

omit [NormedSpace ℝ G] in
theorem nonneg : 0 ≤ size d := sum_nonneg fun _ _ => norm_nonneg _

theorem normalize_size : size (normalize d) ≤ 1 := by
  have hd : 0 ≤ ∑ i, ‖d i‖ := nonneg d
  have he : size (normalize d) = (size d)⁻¹ * size d := by
    simp only [size,normalize,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd),
      mul_sum]
  rw [he]
  rcases hd.eq_or_lt with h|h
  · rw [size,← h,mul_zero]
    exact zero_le_one
  exact (inv_mul_cancel₀ h.ne').le

theorem pay : size d • normalize d = d := by
  rcases (nonneg d).eq_or_lt with h|h
  · rw [← h,zero_smul]
    funext a
    exact (norm_le_zero_iff.mp ((single_le_sum (s := univ)
      (f := fun i => ‖d i‖) (fun _ _ => norm_nonneg _) (mem_univ a)).trans_eq h.symm)).symm
  rw [normalize,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

variable {I : Type} {E : I → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {Q : I → Type} [∀ i, Fintype (Q i)] {S : Finset I}

theorem extract (M : ContinuousMultilinearMap ℝ (fun i : ↥S => Q i.val → E i.val) G)
    (a : ∀ i, Q i → E i) :
    M (fun i => a i.val) =
      (∏ i ∈ S, size (a i)) • M (fun i => normalize (a i.val)) := by
  rw [← prod_attach S (fun i => size (a i))]
  refine Eq.trans ?_ (M.map_smul_univ (fun i => size (a i.val))
    (fun i => normalize (a i.val)))
  exact congrArg M (funext fun _ => (pay _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition
end
