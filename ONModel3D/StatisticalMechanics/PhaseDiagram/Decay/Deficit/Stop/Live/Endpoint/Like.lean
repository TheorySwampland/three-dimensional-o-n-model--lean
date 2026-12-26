module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Small

/-! Raw likelihood and mass comparison over the remaining reports of the final sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Finset Report


variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K j k R : ℕ}
  {P : Protocol V K} {q : V → Ω → ℝ}

theorem factor {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ gain R) (hb : |b| ≤ 1) (z : Bool) :
    1 - gain R ≤ 1 + a * sign z * b ∧ (1 - gain R) * (1 + a * sign z * b) ≤ 1 := by
  have hx : |a * sign z * b| ≤ gain R := by
    rcases sign_eq z with h | h <;> rw [h] <;>
      simp only [abs_mul,abs_neg,abs_one,abs_of_nonneg ha,mul_one] <;>
      exact (mul_le_of_le_one_right ha hb).trans ha'
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1-gain R by linarith [gain_le R])
  exact ⟨by linarith,by nlinarith [sq_nonneg (gain R)]⟩

theorem like_step (hq : Regular q μ) (hg : ∀ i ξ, P.gain i ξ ≤ gain R)
    (i : Fin K) (ξ : Record K) (ω : Ω) :
    (1-gain R)*P.like q i.val ξ ω ≤ P.like q (i.val+1) ξ ω ∧
    (1-gain R)*P.like q (i.val+1) ξ ω ≤ P.like q i.val ξ ω := by
  rw [Protocol.like_succ]
  have h₀ := (P.like_pos hq i.val ξ ω).le
  obtain ⟨h₁,h₂⟩ := factor (P.nonneg i ξ) (hg i ξ) (hq.bound (P.site i) ω) (ξ i)
  rw [mul_comm (1-gain R) (P.like q i.val ξ ω),mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left h₁ h₀,mul_le_of_le_one_right h₀ h₂⟩

theorem like_pow (hq : Regular q μ) (hg : ∀ i ξ, P.gain i ξ ≤ gain R)
    (hj : j ≤ k) (hk : k ≤ K) (ξ : Record K) (ω : Ω) :
    (1-gain R)^(k-j) * P.like q j ξ ω ≤ P.like q k ξ ω ∧
    (1-gain R)^(k-j) * P.like q k ξ ω ≤ P.like q j ξ ω := by
  have h₀ : 0 ≤ 1-gain R := by linarith [gain_le R]
  induction k, hj using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    obtain ⟨h₁,h₂⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨h₃,h₄⟩ := like_step hq hg ⟨k,hk⟩ ξ ω
    rw [Nat.succ_sub h,pow_succ]
    exact ⟨by rw [mul_comm _ (1-gain R),mul_assoc]
              exact (mul_le_mul_of_nonneg_left h₁ h₀).trans h₃,
      by rw [mul_assoc]
         exact (mul_le_mul_of_nonneg_left h₄ (pow_nonneg h₀ _)).trans h₂⟩

theorem like_short (hq : Regular q μ) (hg : ∀ i ξ, P.gain i ξ ≤ gain R)
    (hj : j ≤ k) (hk : k ≤ K) (hd : k-j ≤ length R) (ξ : Record K) (ω : Ω) :
    P.like q j ξ ω ≤ 2 * P.like q k ξ ω ∧ P.like q k ξ ω ≤ 2 * P.like q j ξ ω := by
  obtain ⟨h₁,h₂⟩ := like_pow hq hg hj hk ξ ω
  have h₃ : 1/2 ≤ (1-gain R)^(k-j) := by
    have h₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (gain_pos R).le
    have h := one_add_mul_le_pow (a := -gain R) (by linarith [gain_le R]) (k-j)
    rw [sub_eq_add_neg]
    linarith [length_gain R]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right h₃ (P.like_pos hq j ξ ω).le],
    by linarith [mul_le_mul_of_nonneg_right h₃ (P.like_pos hq k ξ ω).le]⟩

theorem mass_short [IsProbabilityMeasure μ] (hq : Regular q μ) (hg : ∀ i ξ, P.gain i ξ ≤ gain R)
    (hj : j ≤ k) (hk : k ≤ K) (hd : k-j ≤ length R) (ξ : Record K) :
    P.mass q μ j ξ ≤ 2 * P.mass q μ k ξ := by
  rw [Protocol.mass,Protocol.mass,← integral_const_mul]
  exact integral_mono (P.integrable_like hq j ξ) ((P.integrable_like hq k ξ).const_mul _)
    (fun ω => (like_short hq hg hj hk hd ξ ω).1)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
