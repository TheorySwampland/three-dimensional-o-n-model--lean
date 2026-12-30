module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common choices of the terminal prediction length for a
logarithmic subwindow. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Filter Real Meet
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (shield growing depth_room)

variable {σ : Type*} {F : Filter σ} {y : σ → ℝ} {S T : σ → ℕ} {H R ω : ℝ} {L D : ℕ}

theorem room (hT : Tendsto T F atTop)
    (h₀ : ∀ᶠ s in F, 1-log (y s) ≤ T s)
    (he : ∀ᶠ s in F, exp (T s) ≤ 1+(S s:ℝ)) (N : ℕ) (hH : 1 ≤ H) :
    ∀ᶠ s in F, T s+2*N+4 ≤ S s ∧ H*(1+(N:ℝ)+(1-log (y s))) ≤ S s := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hT
  filter_upwards [h₀,he,ht.eventually_ge_atTop (8*H),ht.eventually_ge_atTop (2*N+4:ℝ)]
    with s h₁ h₂ h₃ h₄
  change 8*H ≤ (T s:ℝ) at h₃
  change (2*N+4:ℝ) ≤ (T s:ℝ) at h₄
  have h₆ : (1+(T s:ℝ)/2)^2 ≤ 1+(S s:ℝ) := by
    have h₇ := Real.add_one_le_exp ((T s:ℝ)/2)
    rw [add_comm] at h₇
    refine (pow_le_pow_left₀ (by positivity) h₇ 2).trans ?_
    rw [← Real.exp_natCast_mul,show ((2:ℕ):ℝ)*((T s:ℝ)/2) = T s by push_cast; ring]
    exact h₂
  have h₇ : (T s:ℝ)+H*T s ≤ S s := by
    nlinarith only [h₆,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (T s)),
      mul_nonneg (zero_le_one.trans hH) (Nat.cast_nonneg (T s))]
  constructor
  · have h₈ : (T s:ℝ)+2*N+4 ≤ S s := by
      linarith only [h₄,h₇,le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (T s)) hH]
    exact_mod_cast h₈
  have h₈ : H*(1+(N:ℝ)+(1-log (y s))) ≤ H*(2*T s) :=
    mul_le_mul_of_nonneg_left (by linarith only [h₄,h₁,Nat.cast_nonneg (α := ℝ) N])
      (zero_le_one.trans hH)
  refine h₈.trans ?_
  nlinarith only [h₆,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (T s)),
    Nat.cast_nonneg (α := ℝ) (T s)]

theorem terminal (hy : PositiveScale F y) (hω : 0 < ω) (hL : 8 ≤ 2*ω*L) (hR : 0 < R) :
    ∀ᶠ s in F, (y s)⁻¹ * exp (-(ω*depth y L s)) ≤ R*y s^((3:ℝ)/2) := by
  filter_upwards [shield hy (by positivity : 0 ≤ 2*ω) hL R⁻¹] with s hs
  rw [show 2*ω*((depth y L s:ℝ)/2) = ω*depth y L s by ring,inv_mul_le_iff₀ hR] at hs
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_assoc]
  exact hs

theorem separate (hy : PositiveScale F y) (hD : 2*(L+1) ≤ D) :
    ∀ᶠ s in F, 2*depth y L s ≤ depth y D s := by
  have h₁ : (2:ℝ)*(L+1) ≤ D := by exact_mod_cast hD
  filter_upwards [hy.upper_depth L,depth_room hy h₁] with s hs h
  unfold Meet.window at hs
  have h₂ : 2*(depth y L s:ℝ) ≤ depth y D s := by linarith only [hs,h]
  exact_mod_cast h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
