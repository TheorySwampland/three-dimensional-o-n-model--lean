module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Scale.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale.Result

/-! All numerical comparisons for the low observation are fixed before
choosing the record radius, the face location or the report count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open Filter
open Joint.Control (shrink)

variable {p δ κ τ a b t ε σ ω C : ℝ} {n P₀ : ℕ}

/-- Observation scales at which the two low tests and the marked replies
fit. The intermediate exponent lies between those of the low threshold
and of the fourth-order response. -/
structure Ready (δ κ p : ℝ) (P₀ : ℕ) (C : ℝ) (n : ℕ) : Prop where
  large : 1 ≤ n
  initial : C * thickness n ^ (1/1000:ℝ) ≤ (n:ℝ)^(-(9*(δ/100)/8))
  prices : ∀ τ ≤ (1:ℝ),
    let d := δ/100
    let a := (n:ℝ)^(-d)
    let b := (n:ℝ)^(-(9*d/8))
    let t := (n:ℝ)^(-(5*d/4))
    let ω := (n:ℝ)^(-(P₀:ℝ))
    let x := (n:ℝ)^(-((P₀:ℝ)+1))
    Price p δ τ (shrink κ n) a b (b/2*(√τ+ω)) x (t*√τ+x) (a*(√τ+ω)) (fee n/4)

theorem eventually_ready (hδ : 0 < δ) (hδ' : δ ≤ 1/10^5)
    (hκ : 0 < κ) (hκ' : κ ≤ δ/10^6) (hp : 128 ≤ p) (hmark : 4 ≤ δ*p)
    (hpow : 20 ≤ p*κ/10^5) (hr : ∃ r : ℕ, 1 ≤ r ∧ p = 4*r) (P₀ : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, Ready δ κ p P₀ C n := by
  obtain ⟨r,hr,rfl⟩ := hr
  obtain ⟨M,hM⟩ := Plan.uniform r hr
  let d := δ/100
  have hd : 0 < d := by unfold d; positivity
  have h₁ : -(1/2:ℝ) * (1/1000) < -(9*d/8) := by unfold d; linarith
  have h₂ : -d < 0 := by linarith
  have h₃ : -(9*d/8) < -d := by linarith
  have h₄ : -(5*d/4) < -(9*d/8) := by linarith
  have h₅ : -((P₀:ℝ)+1) < -(9*d/8) + -(P₀:ℝ) := by unfold d; linarith
  have h₆ : -(9*d/8) < -(κ/10000) + -d := by unfold d; linarith
  filter_upwards [eventually_ge_atTop 240,Balance.power_le C h₁,Balance.power_le 100 h₂,
    Balance.power_le 100 h₃,Balance.power_le 4 h₄,Balance.power_le 40 h₅,
    Balance.power_le (100*M) h₆] with n hn hc ha hb ht hx hm
  have hn' : 1 ≤ n := by omega
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  rw [Real.rpow_zero] at ha
  refine ⟨hn',?_,fun τ hτ => ?_⟩
  · rw [thickness,← Real.rpow_mul hn₀.le]
    exact hc
  · refine price hδ (by linarith) hp hmark (by positivity)
      (Control.shrink_pos κ hn').le (fee_le hn hκ hp hpow) hτ (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (neg_nonpos.mpr (Nat.cast_nonneg _)))
      (by positivity) ?_ (by positivity) ?_ ?_ (by positivity) ht ?_ hM ?_
    · change (n:ℝ)^(-d) ≤ _
      linarith only [ha]
    · change (n:ℝ)^(-(9*d/8)) ≤ (n:ℝ)^(-d)/100
      linarith only [hb]
    · rw [← mul_div_assoc,← Real.rpow_add hn₀]
      refine (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 100)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
    · rw [← Real.rpow_add hn₀]
      exact hx
    · rw [shrink,← Real.rpow_add hn₀]
      exact hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
