module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Terminal

/-! The terminal excess of any small cube charges the product of a maximum
cell clock and the clock of the enclosing ball. This estimate is uniform in the
mark and is taken before passing to any subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

variable {ν : Law} {p A ε τ : ℝ}

private theorem decay {β : ℝ} (hβ : 0 < β) (D : ℝ) (d : ℕ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, D * ((2:ℝ)^(k+d))^(-β) ≤ ε := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_add_atTop_nat d)
  have hd := ((tendsto_rpow_neg_atTop hβ).comp h).const_mul D
  rw [mul_zero] at hd
  exact hd.eventually (ge_mem_nhds hε)

private theorem absorb {U X P Z : ℝ≥0∞} {G G' D K L t : ℝ}
    (hτ : 0 < τ) (hG : 0 < G) (hG' : 0 ≤ G') (hK : 0 ≤ K) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hg : G' ≤ D * G) (hs : K * D^2 * L * t ≤ τ * ε)
    (hz : U * Z ≤ ENNReal.ofReal L)
    (hp : ENNReal.ofReal (τ*G) * X ≤ U * P)
    (hq : P ≤ ENNReal.ofReal (K * G'^2 * t) * Z) : X ≤ ENNReal.ofReal (ε*G) := by
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (mul_pos hτ hG)).ne'
    ENNReal.ofReal_ne_top).mp (hp.trans ?_)
  refine (mul_le_mul_right hq U).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_right hz _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ ≤ K * (D*G)^2 * t * L := by gcongr
    _ = K * D^2 * L * t * G^2 := by ring
    _ ≤ τ * ε * G^2 := by gcongr
    _ = _ := by ring

theorem high (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hr : ∀ v, Adaptive.Record ν p A v) (V : Annulus) (hε : 0 < ε) (hτ : 0 < τ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      highMass ν V N j k τ ≤ ENNReal.ofReal (ε * Contact.clock ν j) := by
  obtain ⟨β,hβ,h⟩ := tide_cell (p := p) (A := A) hν hp hp' (le_rfl : 16 ≤ (16:ℕ))
    (by norm_num : (4:ℝ) < 16) (zero_le_one.trans (hr 0).one)
  obtain ⟨K,hK,hc⟩ := h [] Windows.nil 0
  let d := depth V
  filter_upwards [decay hβ (K * boost d^2 * cap A d) d (mul_pos hτ hε)] with k hs
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 3] with j hj hj'
  have hv : 3 ≤ j+d := hj'.trans (Nat.le_add_right _ _)
  filter_upwards [fit hν (hr (j+d)) hv,eventually_ge_atTop ((V.C+2)*2^j)] with N hN hR
  obtain ⟨o,ho⟩ := hN
  have hq := (hc (chart o) (j+d) (j-k) (k+d) ho.ready ho.pristine ho.record
    (by omega) (ends j)).2
  exact absorb hτ (Contact.clock_pos hν j) (Contact.clock_pos hν (j+d)).le hK
    (cap_pos hr d).le (by positivity) (clock_le hν j d) hs (budget hν hr j d o)
    (high_terminal ν V τ o hj hR) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
