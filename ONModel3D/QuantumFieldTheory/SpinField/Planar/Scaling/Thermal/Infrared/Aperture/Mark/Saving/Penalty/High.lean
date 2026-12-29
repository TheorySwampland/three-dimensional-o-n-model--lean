module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty.High.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Packing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First choose a truncation multiple for the enclosing frame.
Then refine the cells until the price on short paths also fits the
budget. Each row needs only a fixed enlargement below the mass cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone.Calm
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture
open scoped ENNReal Classical

open scoped Topology
variable {γ : ℕ → ℝ} {u : ℕ → ℕ} {H ε τ K D : ℝ}

private theorem choose_cost (he : 0 < ε) (ht : 0 < τ) (hK : 0 < K) :
    ∃ D > (0:ℝ), ∀ᶠ k : ℕ in atTop, (D*27)^7 * (K / (2:ℝ)^k) + K ≤ (D*τ)^6 * ε := by
  obtain ⟨D,hD⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (2*K/(τ^6*ε)))).exists
  let d := (2:ℝ)^D
  have hd : 1 ≤ d := one_le_pow₀ one_le_two
  have hh : 2*K ≤ (d*τ)^6 * ε := by
    rw [mul_pow,mul_assoc]
    exact ((div_le_iff₀ (by positivity)).mp hD).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide)) (by positivity))
  have hp : Tendsto (fun k : ℕ => (d*27)^7 * (K / (2:ℝ)^k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).const_div_atTop K).const_mul ((d*27)^7)
  refine ⟨d,zero_lt_one.trans_le hd,?_⟩
  filter_upwards [hp.eventually_le_const hK] with k hk
  linarith only [hh,hk]

private theorem absorb {X A B : ℝ≥0∞} {G : ℝ} {k : ℕ}
    (ht : 0 < τ) (hK : 0 < K) (hd : 0 < D) (hg : 0 < G)
    (hs : (D*27)^7 * (K / (2:ℝ)^k) + K ≤ (D*τ)^6 * ε)
    (hx : (ENNReal.ofReal D * ENNReal.ofReal (τ * G))^6 * X ≤
      (ENNReal.ofReal D * 27)^7 * A + B)
    (ha : A ≤ ENNReal.ofReal (K * G^7 / (2:ℝ)^k))
    (hb : B ≤ ENNReal.ofReal (K * G^7)) :
    X ≤ ENNReal.ofReal (ε * G) := by
  refine (ENNReal.mul_le_mul_iff_right (show (ENNReal.ofReal D * ENNReal.ofReal (τ * G))^6 ≠ 0
    from pow_ne_zero _ (mul_ne_zero (ENNReal.ofReal_pos.mpr hd).ne'
      (ENNReal.ofReal_pos.mpr (mul_pos ht hg)).ne'))
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))).mp ?_
  refine hx.trans ((add_le_add (mul_le_mul_right ha _) hb).trans ?_)
  rw [← ENNReal.ofReal_mul hd.le,← show ENNReal.ofReal 27 = 27 by norm_num,
    ← ENNReal.ofReal_mul hd.le,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ = ((D*27)^7 * (K/(2:ℝ)^k) + K) * G^7 := by ring
    _ ≤ (D*τ)^6 * ε * G^7 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

theorem high (hb : Bounds) (h : Plateau γ u H) (V : Annulus) (he : 0 < ε) (ht : 0 < τ) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      highMass (row h n) V N (u n) l τ ≤
        ENNReal.ofReal (ε * clock (XY.freeState (row h n)) (u n)) := by
  obtain ⟨U,hU,hh⟩ := moments hb
  have hK := toll_pos (extra V) hU
  obtain ⟨D,hD,hd⟩ := choose_cost he ht hK
  have hm := h.short.const_mul ((2:ℝ)^extra V)
  rw [mul_zero] at hm
  filter_upwards [hd] with l hl
  filter_upwards [h.large.eventually (eventually_ge_atTop l),
    hm.eventually_le_const zero_lt_one] with n hn hv
  have hv' : (2:ℝ)^(level V (u n)) * Thermal.m (row h n) ≤ 1 := by
    rw [level_eq,pow_add,mul_comm ((2:ℝ)^(u n)),mul_assoc]
    exact hv
  filter_upwards [hh (row h n) V (u n) l hn hv'] with N hN
  refine (high_whole (row h n) hN.1).trans ?_
  exact absorb ht hK hD (Clock.clock_pos (row h n) _) hl
    (whole_charge (row h n) hn _) hN.2.1 hN.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty
end
