module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The uniform comparison on the physical disk transfers to
relative entropy at a vanishing cost. The rate is uniform in both
sources, even when the agreement tube shrinks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Critical Filter MeasureTheory Real Metric
open Planar.Recovery.Plane (space)
open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (relative)
open UniqueCFT.Modular.Inclusion (Ground)
open Condition.Close (Uniform Along)
open scoped Topology

variable {T C Δ c α τ : ℝ}

private theorem tolerance {m b : ℝ} {k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ T)
    (he : T ≤ m^3) (hb : 0 < b) (h : 1/(m*b)^k ≤ ((m^36)⁻¹)^16/8) :
    1/(m*b)^(k*2) ≤ ((T^9)⁻¹)^30/8 := by
  have hm' := zero_lt_one.trans_le hm
  have ht' := zero_lt_one.trans_le ht
  have h₁ : (m^36)⁻¹ ≤ (T^9)⁻¹ := by
    rw [← one_div,← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact (pow_le_pow_left₀ ht'.le he 9).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hm (by decide))
  have h₂ : (T^9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht)
  rw [pow_mul,← show (1:ℝ)^2 = 1 from one_pow _,← div_pow]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [div_pow,← pow_mul]
  exact div_le_div₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h₁ _).trans
    (pow_le_pow_of_le_one (by positivity) h₂ (by decide))) (by norm_num) (by norm_num)

def price (Δ C : ℝ) := 5000000000 * (1 + 18 * (diskCost Δ 2 * C^4))^2

theorem price_nonneg (Δ C : ℝ) : 0 ≤ price Δ C := by unfold price; positivity

private theorem cost_power (Δ C : ℝ) (ht : 1 ≤ T) :
    5000000000 * (1 + 18 * (diskCost Δ 2 * (C*T)^4))^2 * (T^9)⁻¹ ≤ price Δ C / T := by
  have ht' := zero_lt_one.trans_le ht
  have hp := diskCost_pos Δ 2
  have h₁ : 1 + 18 * (diskCost Δ 2 * (C*T)^4) ≤ (1 + 18 * (diskCost Δ 2 * C^4))*T^4 := by
    linarith only [one_le_pow₀ ht (n := 4)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₁ 2) (by positivity)) (by positivity)).trans_eq ?_
  unfold price
  field_simp

variable {Q : FieldLaw 2} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : Ground H} {J : space Q →ₗᵢ[ℂ] H}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

def cost (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (G : Ground H) (J : space Q →ₗᵢ[ℂ] H) (F : Point 2 → ℝ) : ℝ :=
  relative (planeNet G.net (ball 0 2)) (expect (J (vector hu F))) (expect G.vacuum)

theorem compare (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hd : Δ ∈ Set.Ioo (0:ℝ) 1)
    (hm : Approximable (planeNet G.net (ball 0 2))) (hΩ : ‖G.vacuum‖ = 1)
    (hp : Priced hu G J) (hh : Uniform hu G J)
    (hC : 0 < C) (hα : 0 < α) (hτ : τ < 1) :
    ∀ᶠ T : ℝ in atTop, let m := T^(1/(3-Δ))
      ∀ b : ℝ, m^(-τ) ≤ b → b ≤ 1 → ∀ {F F' : Point 2 → ℝ},
      Upper (3-Δ) (C*T) F → Upper (3-Δ) (C*T) F' →
      Along (ball 0 2) b (α*T) F F' →
      |cost hu G J F - cost hu G J F'| ≤ price Δ C/T := by
  have hδ : 0 < 3-Δ := by linarith only [hd.2]
  have hM := tendsto_rpow_atTop (one_div_pos.mpr hδ)
  obtain ⟨k,hk⟩ := Strong.Opening.comparison_power hτ
  filter_upwards [eventually_ge_atTop 1,(tendsto_id.atTop_mul_const hC).eventually_ge_atTop 1,
    hM.eventually_ge_atTop 8,hh two_pos hα hC hτ (k*2)] with T hT hT' hm' hc
  intro m b hb hb' F F' hF hG ha
  have h₁ : 1 ≤ m := by linarith only [show 8 ≤ m from hm']
  have ht := zero_lt_one.trans_le hT
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := (Real.rpow_pos_of_pos h₂ _).trans_le hb
  have he : T ≤ m^3 := by
    have h₄ := rpow_le_rpow_of_exponent_le h₁ (show 3-Δ ≤ (3:ℝ) by linarith only [hd.1])
    have he : m^(3-Δ) = T := by
      unfold m
      rw [← rpow_mul ht.le,one_div,inv_mul_cancel₀ hδ.ne',rpow_one]
    simpa only [he,rpow_ofNat] using h₄
  have hA : 1 ≤ C*T := by rw [mul_comm]; exact hT'
  have hA' := zero_lt_one.trans_le hA
  obtain ⟨X,hx,hX,ex⟩ := vector_spec hu hd hr hF hA'
  obtain ⟨Y,hy,hY,ey⟩ := vector_spec hu hd hr hG hA'
  have hR : ∀ z ∈ ball (0:ℂ) 2, ‖z‖ ≤ 2 := fun _ hz => (mem_ball_zero_iff.mp hz).le
  have h' := hc b hb hb' isOpen_ball hR hF hG ha hx hy hX hY
  rw [← ex,← ey] at h'
  have hf := hp hA hF
  have hg := hp hA hG
  have hd' := tolerance h₁ hT he h₃ (hk m hm' b hb).2
  have h₅ := diskCost_pos Δ 2
  refine (relative_close hm hΩ hf.2 hg.2 hf.1 hg.1 (by positivity) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hT)) (fun a hA hN => (h' a hA hN).trans hd')).trans ?_
  exact cost_power Δ C hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
