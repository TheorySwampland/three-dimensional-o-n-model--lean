module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Existence
import Mathlib.Tactic.Linarith

/-! Simultaneous control of the strip data and its lower-edge energy
at the real origin with the actual transfer operator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open Filter MeasureTheory Complex
open scoped ContDiff InnerProductSpace Real
open Tip
open UniqueCFT.Modular.Borchers

variable {q C ε : ℝ} {g : ℝ → ℝ} {σ : Measure ℝ}

theorem trial (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : ∀ x, g (-x) = g x) (h : σ ≤ ENNReal.ofReal C • weight q)
    (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∃ τ > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ a b : ℝ, R < a → R < b →
      ∃ (X : ℂ → Lp ℂ 2 σ) (V : Lp ℂ 2 σ),
        X 0 = transfer q h (trajectory q g 0 0 0) ∧
        HasDerivAt (fun t : ℝ => X t) V 0 ∧
        Tip.join a b * energy q h g - ε ≤ (⟪X 0,V⟫_ℂ).im ∧
        Half.Bounded X ∧ (∀ z ∈ strip, ‖X z‖ ^ 2 ≤ K) ∧
        (∀ t : ℝ, X t = transfer q h (trajectory q g (shift a b t) (bend a b t) (logRate a b t))) ∧
        ∀ t : ℝ,
          let u := -Real.exp t
          a*u+b ≠ 0 → |skew a b u| < τ →
          ‖X (t + π*I)‖ ^ 2 = cost q h g (skew a b u) (zoom a b u) := by
  obtain ⟨R,hR,τ,hτ,K,hK,hh⟩ := Packet.exists_curve hq hg hc h
  obtain ⟨B,hB,hd⟩ := trajectory_deriv hq hg hc he h
  let M := max R (B/ε)
  have hm : 0 < M := hR.trans_le (le_max_left ..)
  refine ⟨M,hm,τ,hτ,K,hK,fun a b ha hb => ?_⟩
  obtain ⟨X,hx,hy,hf,hu⟩ := hh a b ((le_max_left ..).trans_lt ha) ((le_max_left ..).trans_lt hb)
  have hp := hm.trans ha
  have hy' := hm.trans hb
  obtain ⟨V,hv,hlo⟩ := hd (M := shift a b) (A := bend a b) (S := logRate a b)
    ((shift_smooth hp hy').of_le (by simp)) ((bend_smooth hp hy').of_le (by simp)) ((logRate_smooth hp hy').of_le (by simp))
    (shift_zero hp hy') (bend_zero hp hy') (logRate_zero hp hy')
  have hzero : X 0 = transfer q h (trajectory q g 0 0 0) := by
    simpa only [ofReal_zero,shift_zero hp hy',bend_zero hp hy',logRate_zero hp hy'] using hf 0
  refine ⟨X,V,hzero,hv.congr_of_eventuallyEq (.of_forall hf),?_,hx,hy,hf,hu⟩
  have hd' := lt_add_of_lt_of_pos ((le_max_right R _).trans_lt ha) hy'
  have he' : B * |(a+b)⁻¹| ≤ ε := by
    rw [abs_of_pos (inv_pos.mpr (add_pos hp hy')), ← div_eq_mul_inv]
    exact (div_le_iff₀ (add_pos hp hy')).mpr
      ((div_lt_iff₀' hε).mp hd').le
  rw [hzero]
  rw [shift_deriv hp hy',bend_deriv hp hy'] at hlo
  exact (sub_le_sub_left he' _).trans hlo

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
