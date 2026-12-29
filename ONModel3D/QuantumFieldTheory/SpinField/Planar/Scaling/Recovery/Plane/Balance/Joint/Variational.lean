module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Variational.Definite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Regular
import Mathlib.Tactic.Linarith

/-! Approximate the minimum over positive definite joint weights
even when the original real density matrices are singular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Filter Matrix
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℝ}

private theorem trace_perturb_le (P : Matrix I I ℝ) {H : Matrix I I ℝ} (hh : H.PosDef)
    {s : ℝ} (hs : 0 < s) : (P*H).trace ≤ (perturb P s * H).trace := by
  rw [perturb,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,trace_smul,smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg hs.le hh.posSemidef.trace_nonneg)

theorem variational (hp : 0 ≤ P) (hq : 0 ≤ Q) {a : ℝ} (ha : fidelity P Q < a) :
    ∃ H : Matrix I I ℝ, H.PosDef ∧ ((P*H).trace + (Q*H⁻¹).trace)/2 < a := by
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hf := fidelity_limit (perturb_limit P) (perturb_limit Q)
    (hs.mono fun _ h => (perturb_pos hp h).posSemidef.nonneg)
    (hs.mono fun _ h => (perturb_pos hq h).posSemidef.nonneg) hp hq
  have ha' : ∀ᶠ s : ℝ in 𝓝[>] 0, fidelity (perturb P s) (perturb Q s) < a :=
    hf.eventually (gt_mem_nhds ha)
  obtain ⟨s,hs0,hs'⟩ := (hs.and ha').exists
  obtain ⟨H,hH,hP,hQ⟩ := variational_definite (perturb_pos hp hs0) (perturb_pos hq hs0)
  refine ⟨H,hH,?_⟩
  have hleP := trace_perturb_le P hH hs0
  have hleQ := trace_perturb_le Q hH.inv hs0
  linarith only [hleP,hleQ,hP,hQ,hs']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
