module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Depth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The circle angle and the polar translation both shrink.
Factoring the two sine quotients before taking limits retains
the normalization even for a rapidly growing depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Set Filter MeasureTheory Real
open Refined.Latitude (belt widths)
open Refined.Bow (pitch)
open Loop (patch Weight)
open scoped Topology

variable {B : ℕ} {θ x : ℝ}

def shift (B : ℕ) (e : Bool) (j : ℕ) (θ : ℝ) :=
  pitch (mesh e j) (depth B (mesh e j)) θ

theorem shift_bounds (B : ℕ) (e : Bool) :
    ∀ᶠ j in atTop, ∀ θ ∈ belt, shift B e j θ ∈ Icc (mesh e j/100) (mesh e j) := by
  filter_upwards [small e one_pos,small e (by norm_num : (0:ℝ) < 1/1000)] with j hj hh θ ht
  exact Bow.tilt_bounds ht hh (chosen B hj).1

theorem shift_zero (B : ℕ) (e : Bool) (ht : θ ∈ belt) :
    Tendsto (fun j => shift B e j θ) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ((shift_bounds B e).mono fun j hj => (hj θ ht).2)
    ((shrinks e).mono_right nhdsWithin_le_nhds)
  filter_upwards [shift_bounds B e,small e one_pos] with j hj hm
  exact (div_nonneg hm.1.le (by norm_num : (0:ℝ) ≤ 100)).trans (hj θ ht).1

private theorem sinc_one {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => sinc (a j)) atTop (𝓝 1) := by
  have hh := (continuous_sinc.tendsto 0).comp ha
  rw [sinc_zero] at hh
  exact hh

private theorem unbend {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto (fun j => a j/b j) atTop (𝓝 x)) :
    Tendsto (fun j => arcsin (a j)/b j) atTop (𝓝 x) := by
  have hu := ha.arcsin
  rw [arcsin_zero] at hu
  have hs := sinc_one hu
  have ht := hb.div hs one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [ha.eventually (Icc_mem_nhds neg_one_lt_zero zero_lt_one),
    hs.eventually_ne one_ne_zero] with j hj hn
  have he : arcsin (a j)*sinc (arcsin (a j)) = a j := by
    by_cases hz : arcsin (a j) = 0
    · simpa only [hz,sin_zero,zero_mul] using sin_arcsin hj.1 hj.2
    rw [sinc_of_ne_zero hz,mul_div_cancel₀ _ hz,sin_arcsin hj.1 hj.2]
  rw [Pi.div_apply,div_eq_iff hn,div_mul_eq_mul_div,he]

private theorem length (e : Bool) (θ : ℝ) :
    Tendsto (fun j => Bow.distance θ (mesh e j)/mesh e j) atTop (𝓝 (sin θ)) := by
  have h := (shrinks e).mono_right nhdsWithin_le_nhds
  have hh := h.div_const 2
  rw [zero_div] at hh
  have hi := ((Real.continuous_sin.tendsto 0).comp hh).const_mul (sin θ)
  simp only [Function.comp_apply] at hi
  rw [sin_zero,mul_zero] at hi
  have he := (sinc_one hh).const_mul (sin θ)
  rw [mul_one] at he
  have hr : Tendsto (fun j => sin θ * sin (mesh e j/2)/(mesh e j/2)) atTop (𝓝 (sin θ)) := by
    refine he.congr' ?_
    filter_upwards [small e one_pos] with j hj
    rw [sinc_of_ne_zero (half_pos hj.1).ne',mul_div_assoc]
  refine (unbend hi hr).congr fun j => ?_
  rw [Bow.distance]
  ring

theorem speed (hB : 0 < B) (e : Bool) (ht : θ ∈ belt) :
    Tendsto (fun j => shift B e j θ / mesh e j) atTop (𝓝 (sin θ / (2*π))) := by
  let h := mesh e
  let n (j : ℕ) := (2:ℝ)^depth B (h j)
  let u (j : ℕ) := Bow.distance θ (h j)/(2*n j)
  let v (j : ℕ) := π/n j
  let a (j : ℕ) := sin (u j)/sin (v j)
  have hv : Tendsto v atTop (𝓝 0) := fine hB e
  have hd : Tendsto h atTop (𝓝 0) := (shrinks e).mono_right nhdsWithin_le_nhds
  have hs : ∀ᶠ j in atTop, a j ∈ Icc (h j/100) (h j/2) := by
    filter_upwards [small e one_pos,small e (by norm_num : (0:ℝ) < 1/1000)] with j hj hh
    exact Bow.ratio_bounds hh (Bow.distance_bounds ht hh) (chosen B hj).1
  have ha : Tendsto a atTop (𝓝 0) := by
    have hu := hd.div_const 2
    rw [zero_div] at hu
    refine squeeze_zero' ?_ (hs.mono fun _ hj => hj.2) hu
    filter_upwards [hs,small e one_pos] with j hj hh
    exact (div_nonneg hh.1.le (by norm_num : (0:ℝ) ≤ 100)).trans hj.1
  have hu : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hd
    · filter_upwards [small e (by norm_num : (0:ℝ) < 1/1000)] with j hj
      change h j ∈ Ioc (0:ℝ) (1/1000) at hj
      exact div_nonneg (by linarith only [hj.1,(Bow.distance_bounds ht hj).1])
        (by unfold n; positivity)
    filter_upwards [small e (by norm_num : (0:ℝ) < 1/1000)] with j hj
    change h j ∈ Ioc (0:ℝ) (1/1000) at hj
    have hn : 1 ≤ n j := one_le_pow₀ (by norm_num)
    exact (div_le_iff₀ (show 0 < 2*n j by linarith only [hn])).mpr
      (by linarith only [(Bow.distance_bounds ht hj).2,mul_le_mul_of_nonneg_left hn hj.1.le])
  apply unbend (b := h) ha
  have hh := ((length e θ).div_const (2*π)).mul ((sinc_one hu).div (sinc_one hv) one_ne_zero)
  rw [div_one,mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [small e (by norm_num : (0:ℝ) < 1/1000)] with j hj
  change h j ∈ Ioc (0:ℝ) (1/1000) at hj
  have hn : 0 < n j := by unfold n; positivity
  have hd : 0 < Bow.distance θ (h j) := by linarith only [(Bow.distance_bounds ht hj).1,hj.1]
  have hu' : 0 < u j := div_pos hd (mul_pos two_pos hn)
  have hv' : 0 < v j := div_pos pi_pos hn
  rw [Pi.div_apply,sinc_of_ne_zero hu'.ne',sinc_of_ne_zero hv'.ne']
  change Bow.distance θ (h j) / h j / (2*π) * (sin (u j) / u j / (sin (v j) / v j)) =
    sin (u j)/sin (v j)/h j
  unfold u v
  have hp := pi_pos
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
end
