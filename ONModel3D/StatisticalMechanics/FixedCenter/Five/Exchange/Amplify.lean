module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Total

/-! A dyadic amplification of a conditional angle gives a lower bound for the corresponding tilted expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange

open Filter MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange mean_add mean_sub mean_const_mul mean_neg mean_const mean_mono continuous_exchange)
open Large.Plane
open Moderate.Exchange
open Closure (q p slack power)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {H ρ F G : (V → Spin N) → ℝ} {u v : E → V} {J s : E → ℝ}
  {c D ε Λ : ℝ}

variable {P : Family N (Fin 5)}

variable [DecidableEq V] {l : ℕ} {t : ℝ}

open Moderate (planar)
open Moderate.Coupling (Distinct)
variable {a b a' b' : Fin N} {A : Cost N D} {B : ℝ}

theorem amplify (hn : Network u v J D) (hab : a ≠ b) (s : E → ℝ) (l : ℕ) :
    p * 4^l * Large.gain u v J a b (exchange u v J) s ≤
      expect (exchange u v J) (localRatio a b u v J 0 s) fun σ =>
        p * tableGain u v J (fun e => 2^l * s e) (fun i => planar a b (σ i)) := by
  let H := exchange (N := N) u v J
  let R := localRatio a b u v J 0 s
  have hH : Continuous H := continuous_exchange _ _ _ _
  have hr : Continuous R := continuous_localRatio s
  have hp (σ) : 0 < R σ := zero_lt_one.trans_le (one_le_localRatio hn.strength (fun _ => le_rfl) s σ)
  have hZ := pos hH hr hp
  have h₁ := Closure.p_gt
  have h₂ := mul_le_mul_of_nonneg_left (entropy hH hr hp) (by positivity : 0 ≤ p * 4^l)
  have hc : Continuous fun σ : V → Spin N => fun i => planar a b (σ i) :=
    continuous_pi fun i => continuous_planar i
  have hG := (continuous_tableGain (u := u) (v := v) hn.strength (fun e => 2^l*s e)).comp hc

  rw [gain_eq hab hn.strength,expect,le_div_iff₀ hZ]
  refine le_trans (le_of_eq (by ring)) (h₂.trans ?_)
  rw [← mean_const_mul]
  refine mean_mono hH (continuous_const.mul (hr.mul (hr.log fun σ => (hp σ).ne')))
    (hr.mul (continuous_const.mul hG)) fun σ => ?_
  have he := mul_le_mul_of_nonneg_left
    (tableGain_pow (u := u) (v := v) hn.strength s (fun i => planar a b (σ i)) l)
    (by positivity : 0 ≤ p)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (hp σ).le)
  simp only [R,localRatio_eq hab,tableGain]
  ring

omit [DecidableEq V] in
theorem same_gain (hJ : ∀ e, 0 ≤ J e) (hab : a ≠ b) (ha' : a' ≠ b')
    (u v : E → V) (s : E → ℝ) :
    Large.gain u v J a b (exchange u v J) s =
      Large.gain u v J a' b' (exchange u v J) s := by
  rw [gain_eq hab hJ,gain_eq ha' hJ]
  refine congrArg Real.log ?_
  have h := mean_plane (u := u) (v := v) (J := J) hab ha' (tableRatio u v J s)
  simpa only [funext fun σ : V → Spin N => localRatio_eq (u := u) (v := v) (J := J) hab s σ,
    funext fun σ : V → Spin N => localRatio_eq (u := u) (v := v) (J := J) ha' s σ] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange
end
