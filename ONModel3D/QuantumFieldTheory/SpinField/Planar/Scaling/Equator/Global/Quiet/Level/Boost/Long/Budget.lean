module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform allowance for a seed, each deleted chip and the
outer equatorial display. Four paid sweeps use the same unit of
charge as these individual displays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Real
open Strong.Hinge (Paid)
open scoped ENNReal

def limit (L : ℝ) := min (1/10^40) (L/10^12)
def fraction (δ : ℝ) := min (1/10^60) (δ/10^18)
def rate (C D s w : ℝ) := (C+D)*(w/s)*log (exp 1/w)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}
    {L δ c a s p m w r b C D : ℝ}

theorem choose (hc : c ∈ Icc (3/2:ℝ) (5/2))
    (ha : a ∈ Ioc 0 (limit L)) (hs : s ∈ Ioc 0 (limit L))
    (hw : w ∈ Ioc 0 (fraction δ*s)) :
    ∃ p m, Size c a s w p m ∧ 4*w ≤ δ*(p/2) ∧ radius a s ≤ L := by
  let p := s/10^16
  have hp : 0 < p := div_pos hs.1 (by norm_num)
  have he : 10^16*p = s := by unfold p; ring
  have hh := hw.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.1.le)
  have hi := hw.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.1.le)
  refine ⟨p,w/p,⟨hc,⟨ha.1,ha.2.trans (min_le_left _ _)⟩,⟨hs.1,hs.2.trans (min_le_left _ _)⟩,
    hw.1,he,div_mul_cancel₀ _ hp.ne',?_⟩,?_,?_⟩
  · rw [div_le_iff₀ hp]
    linarith only [hh,he,hp]
  · unfold p
    linarith only [hi,hw.1]
  unfold radius
  have hu : a ≤ L/10^12 := ha.2.trans (min_le_right _ _)
  have hv : s ≤ L/10^12 := hs.2.trans (min_le_right _ _)
  linarith only [hu,hv,ha.1,hs.1]

namespace Size

variable (h : Size c a s w p m)
include h

theorem log_pos : 0 ≤ log (exp 1/w) :=
  log_nonneg ((le_div_iff₀ h.thickness).mpr
    (by linarith only [h.width,h.depth.2,Real.add_one_le_exp 1]))

theorem rate_pos (hC : 0 ≤ C) (hD : 0 ≤ D) : 0 ≤ rate C D s w :=
  mul_nonneg (mul_nonneg (add_nonneg hC hD) (div_nonneg h.thickness.le h.depth.1.le)) h.log_pos

theorem paid (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 < δ) (hp : Orbit.Priced x M L δ D)
    (hw : 4*w ≤ δ*(p/2)) (hl : radius a s ≤ L)
    (hr : r ∈ Icc (p/2) (radius a s)) (hb : b ∈ Icc w (4*w)) :
    Paid x M r b 0 (10^20*rate C D s w) := by
  have hs := h.depth.1
  have hu := h.thickness
  have he := (half_pos h.small).trans_le hr.1
  have hv := hu.trans_le hb.1
  refine (hp r ⟨he,hr.2.trans hl⟩ b ⟨hv,hb.2.trans
    (hw.trans (mul_le_mul_of_nonneg_left hr.1 hδ.le))⟩).mono ?_
  have hj : b/r ≤ 10^20*(w/s) := by
    rw [div_le_iff₀ he,mul_assoc,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hs]
    have hk := congrArg (fun z : ℝ => z*w) h.pitch
    linarith only [hk,mul_le_mul_of_nonneg_right hb.2 hs.le,
      mul_le_mul_of_nonneg_right hr.1 hu.le,mul_pos h.small hu]
  have hh := Real.log_le_log (div_pos (exp_pos _) hv)
    (div_le_div_of_nonneg_left (exp_pos 1).le hu hb.1)
  have hi := mul_le_mul_of_nonneg_left hh (div_nonneg hv.le he.le)
  refine (mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_right hj h.log_pos)) hD).trans ?_
  unfold rate
  linarith only [mul_nonneg (mul_nonneg hC (div_nonneg hu.le hs.le)) h.log_pos]

theorem price (hC : 0 ≤ C) (hD : 0 ≤ D) :
    Orbit.Turn.pricePair (1/10^16) w (1000*m) (10^20*rate C D s w) C
      (10^20*rate C D s w) ≤ ENNReal.ofReal (10^60*rate C D s w) := by
  have hp := h.rate_pos hC hD
  have hh := h.rising
  have hd : 0 ≤ 4*(1000*m)/(1/10^16) := by positivity
  have hg := h.log_pos
  have hu : 0 ≤ (10^15 * log (exp 1/w))*C := by positivity
  unfold Orbit.Turn.pricePair Pivot.fare
  rw [← ENNReal.ofReal_mul hd]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hi : m = 10^16*(w/s) := by
    rw [← mul_div_assoc,eq_div_iff h.depth.1.ne',← h.pitch,← h.slope]
    ring
  rw [hi]
  unfold rate
  have h₁ := mul_nonneg (div_nonneg h.thickness.le h.depth.1.le) hg
  linarith only [mul_nonneg hC h₁,mul_nonneg hD h₁]

end Size
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
