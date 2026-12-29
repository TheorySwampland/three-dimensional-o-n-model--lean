module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A slightly smaller positive exponent absorbs the logarithmic
factor, uniformly up to the full unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {α β M : ℝ}

private theorem absorb {v : ℝ} (hv : 0 < v) (hu : v ≤ 1) (hα : β < α) :
    v^α * (1+|Real.log v|) ≤ (1+(α-β)⁻¹)*v^β := by
  have hd := sub_pos.mpr hα
  have hp := Real.rpow_pos_of_pos hv (β-α)
  have hl := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hv] at hl
  have h : |Real.log v| ≤ (α-β)⁻¹*v^(β-α) := by
    rw [abs_of_nonpos (Real.log_nonpos hv.le hu),le_inv_mul_iff₀ hd]
    linarith only [hl]
  have hn : 1 ≤ v^(β-α) := by
    linarith only [hl,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hα.le) (Real.log_nonpos hv.le hu)]
  refine (mul_le_mul_of_nonneg_left (add_le_add hn h) (Real.rpow_nonneg hv.le _)).trans_eq ?_
  rw [show v^(β-α) + (α-β)⁻¹*v^(β-α) = (1+(α-β)⁻¹)*v^(β-α) by ring,
    mul_left_comm,← Real.rpow_add hv,show α+(β-α) = β by ring]

theorem Small.power (h : Small S α) (hs : StripEntropy S M) (hβ : 0 < β) (hα : β < α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {t v : ℝ}, 0 ≤ v → v ≤ 1 → Tube.arm S v t ≤ K*v^β := by
  obtain ⟨B,hB,hunit⟩ := h.unit hs
  obtain ⟨δ,C,hδ,_,hC,hsmall⟩ := h
  have hd := sub_pos.mpr hα
  refine ⟨max (C*(1+(α-β)⁻¹)) (B/δ^β),le_max_of_le_left (by positivity),?_⟩
  intro t v hv hu
  rcases hv.eq_or_lt with he|hv
  · subst v
    simp [Tube.arm,Real.zero_rpow hβ.ne']
  rcases le_total v δ with h|h
  · refine (hsmall hv h).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (absorb hv hu hα) hC).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  refine ((Tube.arm_mono hs t) hv.le zero_le_one hu).trans ((hunit t).trans ?_)
  have hi := Real.rpow_le_rpow hδ.le h hβ.le
  have hp := Real.rpow_pos_of_pos hδ β
  exact (div_mul_cancel₀ B hp.ne').symm.le.trans
    (mul_le_mul (le_max_right ..) hi hp.le (le_max_of_le_right (div_nonneg hB hp.le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
