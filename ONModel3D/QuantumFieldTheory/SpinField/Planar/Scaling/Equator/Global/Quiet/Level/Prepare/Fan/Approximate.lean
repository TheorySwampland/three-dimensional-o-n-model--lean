module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Product
import Mathlib.Tactic.Positivity

/-! A mean square approximation of an exponent by finite angular sums
gives a preparation estimate for its projected exponential. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan

open Critical MeasureTheory Real
open Recovery.Plane (space vacuum)
open UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {Ω : H} {hM : Cyclic M Ω} {hM' : Cyclic M.commutant Ω}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {s σ k : ℝ} {V : Lp ℝ 2 Q.toMeasure}

/-- Approximation by angular sums with a fixed open gap and common scale. -/
def Approximates (M : VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (s σ : ℝ) (V : Lp ℝ 2 Q.toMeasure) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (Y : Fin N → Lp ℝ 2 Q.toMeasure),
    0 < N ∧ (∀ i, RayAction M j (Y i)) ∧ (∀ i, Tame Q.toMeasure rate σ (Y i)) ∧
      ‖V - total (rotated ht s Y)‖ ≤ ε

theorem Approximates.prepare (h : Approximates M j ht s σ V)
    (hΩ : ‖Ω‖ ≤ 1) (hj : j (vacuum Q) = Ω) (ha : AngleReach j (standard hM hM') ht)
    (hs : 0 < s) (hs' : s ≤ 1) (hσ : 0 < σ) (hk : 1 ≤ k) (hV : Tame Q.toMeasure rate σ V)
    (hv : MemLp (fun w => exp (V w)) 2 Q.toMeasure) :
    ∃ B ∈ M.commutant, ‖B‖ ≤ budget s (height σ k) k ∧
      ‖j (expVector hv) - B Ω‖ ≤ (capCost+1)/k := by
  obtain ⟨N,Y,hN,hY,hT,he⟩ := h _ (exp_pos (mass σ - height σ k))
  have hl := (height_pos hσ hk).le
  have hU := rotated_tame ht s hT
  have hw := (total_cap_tame hN hl hU).exp_mem rate_pos (mul_pos pi_pos hσ)
  have hcmp := compare hN hσ hk hl hU hV he hv hw
  have hact := factors_action hN (height σ k) hY
  have hc : Cyclic M.commutant.commutant Ω := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact hM
  obtain ⟨B,hB,hb,hh⟩ := near hN hs hs' (zero_lt_one.trans_le hk)
    (traceWords hact hj ha) hΩ hc
  rw [projection_eq ht hl hact hw] at hh
  refine ⟨B,hB,hb,?_⟩
  have hd := dist_triangle (j (expVector hv)) (j (expVector hw)) (B Ω)
  simp only [dist_eq_norm] at hd
  refine hd.trans ?_
  rw [← map_sub,LinearIsometry.norm_map,add_div]
  exact add_le_add hcmp hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan
