module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Screen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a common logarithmic width for all channels. It is also enough depth to reduce the largest target to the local box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Filter Real MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

structure Rate (ν : ProbabilityMeasure Ω) (η : ℝ) (M : ℕ) where
  h : ℝ → ℕ
  error : ℝ → ℝ
  linear : ∃ C ≥ (1:ℝ), ∀ᶠ d in 𝓝[>] (0:ℝ), (h d:ℝ) ≤ C*(1-log d)
  grows : ∀ n, ∀ᶠ d in 𝓝[>] (0:ℝ), n ≤ h d
  reaches : ∀ᶠ d in 𝓝[>] (0:ℝ), 8*⌊d^(-(1/30:ℝ))⌋₊ ≤ 2^(h d)
  screen : ∀ᶠ d in 𝓝[>] (0:ℝ), Screening ν η (h d) (error d)
  small : ∀ s : ℕ, ∀ᶠ d in 𝓝[>] (0:ℝ), s*(2*error d) ≤ d^(6*(M:ℝ))

variable {ν : ProbabilityMeasure Ω} {η b d : ℝ} {M : ℕ}

theorem Rate.poly (w : Rate ν η M) : Poly (fun d => (w.h d:ℝ)) := by
  obtain ⟨C,hC,h⟩ := w.linear
  exact ⟨C,hC,1,h.mono fun _ hd => ⟨Nat.cast_nonneg _,by rwa [pow_one]⟩⟩

private def roundUp (b d : ℝ) := ⌈b*(1-log d)⌉₊

private theorem round_linear (hb : 1 ≤ b) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), (roundUp b d:ℝ) ≤ (b+1)*(1-log d) := by
  filter_upwards [close_to_zero one_pos] with d hd
  have hl := log_large hd.1 hd.2.le
  rw [add_mul,one_mul]
  exact (Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hb) (zero_le_one.trans hl))).le.trans
    (add_le_add le_rfl hl)

private theorem round_grows (hb : 1 ≤ b) (n : ℕ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), n ≤ roundUp b d := by
  filter_upwards [close_to_zero (exp_pos (-(n:ℝ)))] with d hd
  have h := log_le_log hd.1 hd.2.le
  rw [log_exp] at h
  have hl : (n:ℝ) ≤ 1-log d := by linarith only [h]
  exact Nat.cast_le.mp ((hl.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hl) hb)).trans
    (Nat.le_ceil _))

private theorem round_reaches (hb : log 8 + 1 ≤ log 2 * b) (hd : 0 < d) (hd' : d ≤ 1) :
    8*⌊d^(-(1/30:ℝ))⌋₊ ≤ 2^(roundUp b d) := by
  have hl := log_large hd hd'
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have he : log 8 + log d * (-(1/30)) ≤ log 2 * (roundUp b d:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) h₂.le)
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (zero_le_one.trans hl))
    have h₈ := log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    rw [add_mul,one_mul]
    linarith only [le_mul_of_one_le_right h₈ hl,hl]
  have hu := exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 8),
    ← Real.rpow_def_of_pos hd,← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    Real.rpow_natCast] at hu
  have hh := (mul_le_mul_of_nonneg_left (Nat.floor_le (rpow_nonneg hd.le (-(1/30:ℝ))))
    (show (0:ℝ) ≤ 8 by norm_num)).trans hu
  exact_mod_cast hh

private theorem round_small {a C : ℝ} (hb : 1 ≤ b) (ha : 0 < a) (hC : 0 < C)
    (hb' : 6*(M:ℝ)+1 ≤ a*b) (s : ℕ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), (s:ℝ)*(2*(C*(1+(roundUp b d:ℝ))^2*exp (-(a*(roundUp b d:ℝ)))))
      ≤ d^(6*(M:ℝ)) := by
  have hp : Poly (fun d => (roundUp b d:ℝ)) :=
    ⟨b+1,by linarith only [hb],1,(round_linear hb).mono fun _ h =>
      ⟨Nat.cast_nonneg _,by rwa [pow_one]⟩⟩
  have hu := (Poly.const (show 0 ≤ (s:ℝ)*2*C by positivity)).mul (((Poly.const zero_le_one).add hp).pow 2)
  filter_upwards [close_to_zero one_pos,hu.absorb one_pos] with d hd hx
  have hl := log_large hd.1 hd.2.le
  have he : exp (-(a*(roundUp b d:ℝ))) ≤ d^(6*(M:ℝ)+1) := by
    rw [Real.rpow_def_of_pos hd.1]
    apply exp_le_exp.mpr
    have hz := (mul_le_mul_of_nonneg_right hb' (zero_le_one.trans hl)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha.le :
        a*b*(1-log d) ≤ a*(roundUp b d:ℝ))
    linarith only [hz,Nat.cast_nonneg (α := ℝ) M]
  calc
    _ = (s:ℝ)*2*C*(1+(roundUp b d:ℝ))^2 * exp (-(a*(roundUp b d:ℝ))) := by ring
    _ ≤ (s:ℝ)*2*C*(1+(roundUp b d:ℝ))^2 * d^(6*(M:ℝ)+1) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((s:ℝ)*2*C*(1+(roundUp b d:ℝ))^2 * d^(1:ℝ))*d^(6*(M:ℝ)) := by
      rw [Real.rpow_add hd.1]
      ring
    _ ≤ _ := mul_le_of_le_one_left (rpow_nonneg hd.1.le _) hx

theorem rates (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ {η : ℝ}, η ≤ δ → ∀ M : ℕ, Nonempty (Rate ν η M) := by
  obtain ⟨δ,C,a,hδ,hC,ha,hs⟩ := screening hν
  refine ⟨δ,hδ,fun {η} hη M => ?_⟩
  let b := max 1 (max ((6*(M:ℝ)+1)/a) ((log 8 + 1)/log 2))
  have hb : 1 ≤ b := le_max_left _ _
  have hb' : 6*(M:ℝ)+1 ≤ a*b := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hb'' : log 8 + 1 ≤ log 2 * b := by
    rw [mul_comm]
    exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp
      ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨⟨roundUp b,fun d => C*(1+(roundUp b d:ℝ))^2*exp (-(a*(roundUp b d:ℝ))),
    ⟨b+1,by linarith only [hb],round_linear hb⟩,round_grows hb,
    (close_to_zero one_pos).mono fun _ hd => round_reaches hb'' hd.1 hd.2.le,
    (round_grows hb 16).mono fun _ hd => hs hη _ hd,round_small hb ha hC hb'⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
