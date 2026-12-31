module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Scaled.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Between one and both gain exponents choose a common power
for the local covariance and the preparation of the difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Removal

open Critical Filter MeasureTheory Real Metric Set
open Planar.Recovery.Plane (future space)
open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Shade (amount amount_pos limit limit_pos rest Bounds)
open Cylinder (center)
open scoped Topology Pointwise

variable {Δ A q t s : ℝ} {w p : ℂ}

structure Order (Δ q : ℝ) : Prop where
  one : 1 < q
  low : q < 2*Δ
  high : 2*q < 3-Δ

theorem select (ha : 1/2 < Δ) (hb : Δ < 1) : ∃ q, Order Δ q := by
  obtain ⟨q,hq,h⟩ := exists_between (lt_min (by linarith only [ha] : 1 < 2*Δ)
    (by linarith only [hb] : 1 < (3-Δ)/2))
  exact ⟨q,hq,h.trans_le (min_le_left ..),by linarith only [h.trans_le (min_le_right ..)]⟩

theorem eventually {a b D : ℝ} (h : b < a) (C : ℝ) (hD : 0 < D) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), C*s^a < s^b*D := by
  have ht := (Decay.power (sub_pos.mpr h)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const hD] with s hs he
  change 0 < s at hs
  have hv := mul_lt_mul_of_pos_left he (rpow_pos_of_pos hs b)
  rwa [mul_left_comm,← rpow_add hs,show b+(a-b) = a by ring] at hv

def radius (t s : ℝ) := t*(100*s)

theorem order (h : Order Δ q) (hΔ : Δ < 1) (hA : 0 < A) (ht : 0 < t) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s ≤ 1 ∧ radius t s ≤ 1 ∧ s^q ≤ 1/32 ∧
      Noise.cost (limit (t*10) Δ A)*s^q ≤ 1/2 ∧
      ∀ w : ℂ, ‖w‖ ≤ t*6 → Bounds Δ A (t*10) (limit (t*10) Δ A) (8*radius t s) (s^q)
        (center w (radius t s)) := by
  let L := t*10
  let C := A*Cylinder.scale Δ*(800*t)^(2-Δ)
  have hs := limit_pos hA L Δ
  have hq := Decay.power (zero_lt_one.trans h.one)
  have hc := hq.const_mul (Noise.cost (limit L Δ A))
  rw [mul_zero] at hc
  have hf := eventually h.high (C*(800*t)) hs
  have hg := eventually (by linarith only [h.high,hΔ] : q < 2-Δ) (C*(2*L)) hs
  have hr : Tendsto (radius t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h₀ : Continuous (radius t) := by unfold radius; fun_prop
    simpa only [show radius t 0 = 0 by simp [radius]] using
      ((h₀.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    hr.eventually_le_const one_pos,hr.eventually_le_const (by positivity : 0 < t/2),
    hq.eventually_le_const (by norm_num : (0:ℝ) < 1/32),hc.eventually_le_const (half_pos one_pos),
    hf,hg] with s h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change 0 < s at h₁
  have hp : 0 < radius t s := by unfold radius; positivity
  refine ⟨h₁,le_of_lt h₂,h₃,h₅,h₆,fun w hw => ⟨by positivity,Cylinder.center_time _ _,?_,?_,?_⟩⟩
  · change w.im + -(radius t s) + 8*radius t s ≤ _
    linarith only [Complex.im_le_norm w,hw,h₄,ht]
  · rw [show 8*radius t s = (800*t)*s by unfold radius; ring,mul_rpow (by positivity) h₁.le,
      sq,← rpow_add h₁]
    rw [show 3-Δ = (2-Δ)+1 by ring,rpow_add_one h₁.ne'] at h₇
    unfold C L at h₇
    rw [two_mul q] at h₇
    linarith only [h₇]
  rw [show 8*radius t s = (800*t)*s by unfold radius; ring,mul_rpow (by positivity) h₁.le]
  unfold C L at h₈
  linarith only [h₈]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Removal
