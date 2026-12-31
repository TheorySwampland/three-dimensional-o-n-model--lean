module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Result
import Mathlib.Tactic.Positivity

/-! Choose a common neighbourhood before the letter recursion.
The same background field then works for every propagation of the
letter estimate, including recursions on different finite boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace E] [CompleteSpace U]
    {T : Type*} [NormedAddCommGroup T]
    {C b d γ J P L δ : ℝ} {M : ℕ}
    {curve : T → Acceleration.Data E U} {start : T → U → E} {advance : T → ℕ → E → E}

theorem solve (hb : Acceleration.Budget M C b d γ) (h : Acceleration.Input C b d γ J curve start advance)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ K > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ᶠ t in 𝓝 (0:T), ∃ v : U, ∃ B : ℕ → E,
      A*‖t‖ ≤ δ ∧ ‖v‖ ≤ K*‖t‖ ∧ (∀ j, ‖B j‖ ≤ K*‖t‖*Acceleration.rate b d γ^j) ∧
      Acceleration.Background (start t) (advance t) v B ∧
      ∀ D : ℕ → ℝ, D 0 ≤ P*‖t‖ →
        (∀ j, D j ≤ δ → D (j+1) ≤ (b^(M+1))⁻¹/2 * D j + L*‖B j‖) →
        ∀ j, D j ≤ A*‖t‖*((b^(M+1))⁻¹)^j := by
  obtain ⟨K,hK,hk⟩ := Acceleration.solve hb h
  let r := (b^(M+1))⁻¹
  have hr : 0 < r := hb.rate_pos.trans hb.fast
  have hu : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb.large.le)
  let A := charge P L K r
  have ht : Tendsto (fun t : T => A*‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using
      ((continuous_norm.tendsto (0:T)).const_mul A)
  refine ⟨K,hK,A,charge_nonneg hP hL hK.le hr,?_⟩
  filter_upwards [hk,ht.eventually_le_const hδ] with t h₁ h₂
  obtain ⟨v,B,hv,hB,he⟩ := h₁
  refine ⟨v,B,h₂,hv,hB,he,fun D hi hs => recurrence hP hL hK.le hr hu (norm_nonneg t)
    h₂ (B := B) (fun j => ?_) hi hs⟩
  exact (hB j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb.rate_pos.le hb.fast.le _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast
end
