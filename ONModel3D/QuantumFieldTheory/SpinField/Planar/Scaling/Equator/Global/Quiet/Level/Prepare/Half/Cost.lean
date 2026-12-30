module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Half.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Bound.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Combine the angular and norm costs and divide by the original
preparation norm. Only the relative sector error needs this division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Real Fan

/-- The coefficient of the fourth power of the source strength. -/
def prepareCost (Δ : ℝ) : ℝ :=
  (sectorCost Δ + 4) * widthCost (prepareScale Δ) + (capCost+1)

theorem prepareCost_pos (Δ : ℝ) : 0 < prepareCost Δ := by
  have := sectorCost_pos Δ
  have := widthCost_pos (prepareScale_pos Δ)
  have := capCost_pos
  unfold prepareCost
  positivity

theorem width_error (Δ : ℝ) {A k : ℝ} (hA : 1 ≤ A) (hk : 1 ≤ k) :
    (sectorCost Δ + 4) * (A^2 * width (A * prepareScale Δ) k) + (capCost+1)/k ≤
      prepareCost Δ * A^4 * (1+log k)/k := by
  have h₀ := zero_lt_one.trans_le hk
  have h₁ := sectorCost_pos Δ
  have h₂ := capCost_pos
  have h₃ : 1 ≤ A^4 * (1+log k) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (le_add_of_nonneg_right (log_nonneg hk))
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (width_le hA (prepareScale_pos Δ) hk)
      (by positivity : 0 ≤ sectorCost Δ + 4))
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ capCost+1) h₃)
      h₀.le)).trans_eq ?_
  unfold prepareCost
  ring

namespace Fan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x y Ω : H} {E F : ℝ} {B : H →L[ℂ] H}

theorem normalize (hp : 1 ≤ ‖x‖) (he : ‖x-y‖ ≤ E * ‖x‖) (hB : B ∈ M) (hf : ‖y-B Ω‖ ≤ F) :
    ∃ Y ∈ M, ‖Y‖ ≤ ‖B‖ ∧ ‖((‖x‖⁻¹ : ℝ) : ℂ) • x - Y Ω‖ ≤ E + F := by
  have hp' := zero_lt_one.trans_le hp
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • B,M.toStarSubalgebra.smul_mem hB _,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hp').le,inv_mul_le_iff₀ hp']
    exact le_mul_of_one_le_left (norm_nonneg _) hp
  rw [smul_apply,← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hp').le,
    inv_mul_le_iff₀ hp',mul_add,mul_comm ‖x‖ E]
  have hh := dist_triangle x y (B Ω)
  simp only [dist_eq_norm] at hh
  exact hh.trans (add_le_add he (hf.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hf) hp)))

end Fan
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end
