module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Improvement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Index
import Mathlib.Tactic.Linarith

/-! # Elimination of the time-dependent arm cost

The sampled loss estimate is used twice. First it gives the same power
bound at every length with half the previous time-dependent error.
After iteration the same estimate has no error term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M z : ℝ} {k : ℕ} {H : ℝ → ℝ}

private theorem absorb_power {C F D A b u : ℝ} {j : ℕ}
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hA : 1 ≤ A) (hA' : 8*C*F ≤ A)
    (hu : u ∈ Ioc (0:ℝ) 1) (hi : (j:ℝ)+1 ≤ F * (1 + |log u|))
    (hb : D*b^(1/32:ℝ) ≤ 1/2) :
    C*((j:ℝ)+1) + A*D*b^(1/32:ℝ) ≤ A*u^(-1/4:ℝ) := by
  have hh := log_le_sub_one_of_pos (rpow_pos_of_pos hu.1 (-1/4))
  rw [log_rpow hu.1] at hh
  have hx : 1 + |log u| ≤ 4*u^(-1/4:ℝ) := by
    rw [abs_of_nonpos (log_nonpos hu.1.le hu.2)]
    linarith only [hh]
  have hp : 1 ≤ u^(-1/4:ℝ) := by linarith only [hh,log_nonpos hu.1.le hu.2]
  have h₁ := mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left hx hF)) hC
  have h₂ := mul_le_mul_of_nonneg_right hA' (zero_le_one.trans hp)
  have h₃ := mul_le_mul_of_nonneg_left hb (zero_le_one.trans hA)
  have h₄ := mul_le_mul_of_nonneg_left hp (zero_le_one.trans hA)
  linarith only [h₁,h₂,h₃,h₄]

theorem Gain.halve (h : Gain S (Potential.opening z) k) (hs : StripEntropy S M)
    (hc : Sample S (Potential.opening z)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ H, Initial S k H → ∀ d : ℝ, 0 ≤ d →
      Control S k H A d → Control S k H A (d/2) := by
  obtain ⟨D,_,hD⟩ := h
  obtain ⟨C,hC,hC'⟩ := hc k
  have hsmall : Tendsto (fun j => D * Potential.opening z j ^ (1/32:ℝ)) atTop (𝓝 0) := by
    have hb := (Potential.opening_valid (le_refl (exp z))).small
    simpa only [zero_rpow (by norm_num : (1/32:ℝ) ≠ 0),mul_zero] using
      ((hb.mono_right nhdsWithin_le_nhds).rpow_const
        (.inr (by norm_num : (0:ℝ) ≤ 1/32))).const_mul D
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hD.and (hC'.and
    (hsmall.eventually_le_const (by norm_num : (0:ℝ) < 1/2))))
  obtain ⟨F,hF,hF'⟩ := below z N
  let A := max 1 (8*C*F)
  have hA : 1 ≤ A := le_max_left ..
  refine ⟨A,hA,fun H hi d hd he t u hu => ?_⟩
  obtain ⟨j,hj,_,hv,hh⟩ := hF' u hu
  obtain ⟨h₁,h₂,h₃⟩ := hN j hj
  have hp : 0 < Potential.opening z j := exp_pos _
  refine (arm_window hs (half_pos hp).le (length_pos hp) hv t k).trans ?_
  refine (add_le_add (h₂ t) (h₁ H A d hi hA hd he t)).trans ?_
  have ha := absorb_power hC hF hA (le_max_right ..) hu hh h₃
  linarith only [ha]

theorem Gain.control (h : Gain S (Potential.opening z) k) (hs : StripEntropy S M)
    (hc : Sample S (Potential.opening z)) (hi : Initial S k H) :
    ∃ A : ℝ, 1 ≤ A ∧ Control S k H A 0 := by
  obtain ⟨A,hA,he⟩ := h.halve hs hc
  have step (n : ℕ) : Control S k H A ((1/2:ℝ)^n) := by
    induction n with
    | zero => simpa only [pow_zero] using hi.control (zero_le_one.trans hA)
    | succ n ih =>
      rw [pow_succ,← div_eq_mul_one_div]
      exact he H hi _ (by positivity) ih
  refine ⟨A,hA,fun t u hu => ?_⟩
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  exact ge_of_tendsto (((h₀.mul_const (H t)).const_add (A*u^(-1/4:ℝ))))
    (.of_forall fun n => step n t u hu)

theorem Gain.loss_bound (h : Gain S (Potential.opening z) k) (hs : StripEntropy S M)
    (hc : Sample S (Potential.opening z)) (hi : Initial S k H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop, ∀ t,
      (∫ s in Potential.band k,
        loss S (Potential.opening z j/2) (length (Potential.opening z j)) (t+s)) ≤
        D * Potential.opening z j ^ (1/32:ℝ) := by
  obtain ⟨A,hA,hA'⟩ := h.control hs hc hi
  obtain ⟨D,hD,hD'⟩ := h
  refine ⟨A*D,mul_nonneg (zero_le_one.trans hA) hD,?_⟩
  filter_upwards [hD'] with j hj t
  simpa only [zero_mul,zero_div,add_zero] using hj H A 0 hi hA le_rfl hA' t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
