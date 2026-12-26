module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Update

/-! The entropy cost at an exact coordinate is controlled by a one-site density
from the regular signal family, with a quadratic error in the external potentials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Moderate.Record Information PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {Ω κ : Type} [TopologicalSpace Ω] [Fintype κ]

theorem gain_approx (D : Channel Ω κ) (P M : Expectation Ω) {F G : Ω → ℝ}
    (hF : Continuous F) (hG : Continuous G) {l r : ℝ} (h : ∀ x, |F x - l * G x| ≤ r) :
    D.gain P (centered M F) ≤ 2 * l ^ 2 * D.gain P (centered M G) + 8 * r ^ 2 := by
  have hx (Q : Expectation Ω) : |Q F - l * Q G| ≤ r := by
    rw [← Q.mul l hG, ← Q.sub hF (hG.const_mul _)]
    exact Q.abs_le (hF.sub (hG.const_mul _)) h
  have hy (Q : Expectation Ω) :
      Q (centered M F) ^ 2 ≤ 2 * l ^ 2 * Q (centered M G) ^ 2 + 8 * r ^ 2 := by
    rw [centered_eq M Q F hF, centered_eq M Q G hG]
    have h₁ := abs_le.mp (hx Q)
    have h₂ := abs_le.mp (hx M)
    have he : |Q F - M F - l * (Q G - M G)| ≤ 2 * r :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hw := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hw
    nlinarith [sq_nonneg (Q F - M F - 2 * l * (Q G - M G))]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hy (D.lawAt P i)) (D.mass_pos P i).le
  refine hs.trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, D.mass_sum, one_mul]
  rw [Channel.gain, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def toll : ℝ := (bottom ^ 2)⁻¹ * Record.toll

theorem toll_pos : 0 < toll := by
  have : 0 < bottom := Real.exp_pos _
  exact mul_pos (by positivity) (one_pos.trans_le one_le_toll)

variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {s h β : ℝ} {k : ℕ}
  (D : Channel (DyadicTorus k → Spin N) κ)

theorem quotient_gain (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (P M : Expectation (DyadicTorus k → Spin N)) (z : Disc a b) (x : DyadicTorus k) :
    D.gain P (centered M (signal (quotient hab s h z) x)) ≤
      Record.toll * (D.gain P (centered M (signal (density hab z) x)) + (s + h) ^ 2) := by
  have ht := gain_approx D P M (continuous_signal (continuous_quotient_section hab z) x)
    (continuous_signal (continuous_density hab z) x)
    (l := (Pressure.base N)⁻¹) (r := 2 * Real.exp 6 * (h + s))
    fun τ => abs_quotient_sub_le hab hs hs1 hh hh1 z (τ x)
  have he : 8 * (2 * Real.exp 6 * (h + s)) ^ 2 = 32 * Real.exp 12 * (s + h) ^ 2 := by
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
    norm_num
    ring
  have hb : 2 * (Pressure.base N)⁻¹ ^ 2 ≤ Record.toll := by
    have h₁ := base_inv_sq_le (joinSpin hab (z, 1))
    unfold Record.toll
    linarith [Real.exp_pos 12]
  have hc : 32 * Real.exp 12 ≤ Record.toll := le_add_of_nonneg_left (by positivity)
  rw [he] at ht
  rw [mul_add]
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right hb (D.gain_nonneg _ _))
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))

theorem increment_insert (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    {S : Finset (Vertex (DyadicTorus k))} (hS : ∀ t, Sum.inl t ∉ S)
    {x : DyadicTorus k} (hx : Sum.inr x ∉ S) (σ : Config (DyadicTorus k) N) :
    let P := record hab (continuous_dyadicAction β a b k s h) S σ
    let Q := record hab (continuous_dyadicAction β a b k s h) (insert (.inr x) S) σ
    let M := priorLaw β a b k s h
    let z := spinProj a b (σ (.inr x))
    D.increment P Q ≤ toll * (D.gain P (centered M (signal (density hab z) x)) + (s + h) ^ 2) := by
  intro P Q M z
  rw [toll, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (quotient_gain hab D hs hs1 hh hh1 P M z x)
    (by positivity))
  refine D.increment_le P Q M (continuous_signal (continuous_quotient_section hab z) x)
    (show 0 < bottom from Real.exp_pos _) (fun τ => bottom_le_quotient hab hs hs1 hh hh1 z (τ x)) ?_
  exact fun i => record_insert hab hs hs1 hh hh1 (D.cont i) hS hx σ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
