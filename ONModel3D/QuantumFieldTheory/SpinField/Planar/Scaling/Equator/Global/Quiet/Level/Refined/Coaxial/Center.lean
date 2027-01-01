module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Charts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The changes at the two ends of the elementary angular interval occur strictly inside the clipped lens. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace


open Stack.Portal (Rigid place)
open Refined.Stack (Local stage probe)

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z : ℂ}

structure Centered (a : ℝ) (x : Space) : Prop where
  inner : x 1 ∈ Icc (-a+a/10^11) (a-a/10^11)
  close : ‖x-place a‖ ≤ a/10

namespace Centered

variable (c : Centered a x)
include c

theorem middle :
    (x 1)^2 + a^2/10^11 ≤ a^2 := by
  have hx : |x 1| ≤ a-a/10^11 :=
    abs_le.mpr ⟨by linarith only [c.inner.1],c.inner.2⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  linarith only [hh,sq_nonneg a]

theorem enough (ha : a ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ = 1) :
    a^2 ≤ 10^12*size a x := by
  have hh := square_error ha hx
  linarith only [c.middle,(abs_le.mp hh).1,size_nonneg a x]

theorem regular (ha : a ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ = 1) :
    Regular a x := by
  unfold Regular
  linarith only [c.enough ha hx,size_nonneg a x]

theorem small :
    |gap a x| ≤ a/10 := by
  have hy := (component _ 0).trans c.close
  change |x 0 - √(1-a^2)| ≤ _ at hy
  rwa [gap,abs_sub_comm]

theorem negative (ha : a ∈ Ioc (0:ℝ) (1/10000)) (hx : ‖x‖ = 1)
    (hy : |x 2| ≤ 4*|gap a x|) : gap a x < 0 := by
  have hk : a ∈ Ioc (0:ℝ) 1 := ⟨ha.1,ha.2.trans (by norm_num)⟩
  have hl : 9/10 ≤ √(1-a^2) := by
    apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    linarith only [root hk,pow_le_pow_left₀ ha.1.le ha.2 2]
  have hc : 1 ≤ √(1-a^2)+x 0 := by
    have hh := (abs_le.mp c.small).2
    unfold gap at hh
    linarith only [hh,ha.2,hl]
  have he : gap a x * (√(1-a^2) + x 0) = (x 1)^2 - a^2 + (x 2)^2 := by
    have ht := coords x
    rw [hx] at ht
    unfold gap
    linarith only [ht,root hk]
  by_contra! hd
  rw [abs_of_nonneg hd] at hy
  have ht := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at ht
  have hh := mul_le_mul_of_nonneg_left
    ((abs_le.mp c.small).2.trans (show a/10 ≤ 1/100000 by linarith only [ha.2])) hd
  linarith only [hd,he,ht,hh,mul_le_mul_of_nonneg_left hc hd,c.middle,sq_pos_of_pos ha.1]

end Centered

theorem eleventh (ha : a ∈ Ioc (0:ℝ) (1/10^60)) : a^11 ≤ a^2/10^20 := by
  have hb := pow_le_pow_of_le_one ha.1.le (ha.2.trans (by norm_num : (1:ℝ)/10^60 ≤ 1))
    (by decide : 3 ≤ 11)
  linarith only [hb,mul_le_mul_of_nonneg_left ha.2 (sq_nonneg a),sq_nonneg a]

namespace Charts

variable (h : Charts E C β θ a b U u s t ε g X Y Q T V M N)
include h

theorem positive_band (hr : r ∈ widths) (hz : z ∈ Stack.last g r b U \ Stack.first g r b U)
    (hb : Stack.bearing g r z ∈ Icc s t) :
    let x := physical θ Q r z
    Band a (steep a θ g r) x ∧ gap a x < 0 ∧ x 2 ≤ -(a^11) := by
  let x := physical θ Q r z
  have hc : Centered a x := ⟨(h.positive _ hr _ hz hb).1,(h.positive _ hr _ hz hb).2⟩
  have hx := unit θ Q r z
  have he := h.on_band hr (hc.regular h.toPacket.valid hx) hz
  have ht := h.toPacket.bounded hr
  obtain ⟨h₁,h₂⟩ := band_bounds ht he
  have hd := hc.negative h.toPacket.small_chord hx h₁
  have hy := (band_neg ht he hd (le_refl _) (show -1+1/1000 ≤ steep a θ g r by
    linarith only [ht.1])).2.2
  refine ⟨he,hd,?_⟩
  have hm := hc.enough h.toPacket.valid hx
  unfold size at hm
  rw [abs_of_neg hy] at hm h₂
  linarith only [hm,h₂,hy,eleventh h.chord]

end Charts

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
