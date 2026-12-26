module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Report.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Rate

/-! Slack between the low thresholds and the external fourth-order
response. The error in the first two replies retains its gain for very
small observation strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open Filter
open Joint.Control (shrink)

variable {p δ κ τ a b t ε σ ω C : ℝ} {n P₀ : ℕ}

theorem fee_le (hn : 240 ≤ n) (hκ : 0 < κ) (hp : 128 ≤ p) (hpow : 20 ≤ p*κ/10^5) :
    6 * shrink κ n ^ p ≤ fee n / 4 := by
  have hn' : 1 ≤ n := by omega
  have h₁ := Control.shrink_fee hn hpow
  have h₂ := Control.shrink_pos κ hn'
  have h₃ := Real.rpow_le_rpow_of_exponent_ge h₂ (Control.shrink_le hκ hn')
    (show p/2 ≤ p by linarith)
  linarith only [h₁,h₃,Control.fee_pos hn',Real.rpow_nonneg h₂.le p]

theorem price {budget : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/32)
    (hp : 128 ≤ p) (hmark : 4 ≤ δ*p) (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hfee : 6 * ε^p ≤ budget) (hτ' : τ ≤ 1)
    (hω : 0 ≤ ω) (hω' : ω ≤ 1) (ha : 0 < a) (ha' : a ≤ 1/100)
    (hb : 0 ≤ b) (hb' : b ≤ a/100) (hab : a*(a/100) ≤ b)
    (ht : 0 ≤ t) (ht' : 4*t ≤ b) (hx : 40*σ ≤ b*ω)
    (hC : Plan.Uniform p C) (hroom : 100*C*b ≤ ε*a) :
    Price p δ τ ε a b (b/2*(√τ+ω)) σ (t*√τ+σ) (a*(√τ+ω)) budget := by
  have h₀ := Real.sqrt_nonneg τ
  have h₁ : √τ ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa only [one_pow] using hτ'⟩
  have h₂ := mul_le_of_le_one_right hb hω'
  have h₃ := mul_le_of_le_one_right ht h₁
  have h₄ := mul_nonneg hb h₀
  have h₅ := mul_le_mul_of_nonneg_right hb' (add_nonneg h₀ hω)
  have h₆ := mul_nonneg ha.le hω
  have h₇ := mul_nonneg ha.le h₀
  have h₈ : b/2 * (√τ + ω) ≤ b := by
    linarith only [mul_le_of_le_one_right hb h₁,h₂]
  refine ⟨fun B hB => ⟨by linarith,hδ,hδ',hB,ha,ha',hb,hb',hab,h₈⟩,
    hp,hmark,hσ,hε,hfee,?_,?_,?_,?_,?_,C,hC,?_⟩
  · linarith only [hx,h₂,hb',ha']
  · linarith only [hx,h₄,hσ]
  · linarith only [ht',h₃,hx,h₂,hσ]
  · rw [Real.sqrt_mul (by norm_num),show √(4:ℝ) = 2 by norm_num]
    linarith only [h₅,h₆,h₇]
  · linarith only [h₅,h₆,h₇,hx,mul_le_mul_of_nonneg_right ht' h₀,hσ]
  · linarith only [hroom]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
