module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Slice.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative of the translated half density is the sum
of the two radial contributions, including the singular term
from the boundary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open MirrorCap.Shift (tick tick_zero before)
open Planar.Recovery.Plane (future)
open Mean (Functional)
open scoped Topology

variable {φ : Functional} {A C K d s : ℝ} {F : Point 2 → ℝ} {g q : ℝ → ℝ}

theorem strip_limit (h : Invariant φ) (hg : Continuous g)
    (hi : Integrable (fun x : Point 2 => g (radius x)))
    (hi' : Integrable (fun x : Point 2 => g (radius x)/(2*radius x)))
    (hr : IntegrableOn (fun r => r*g r) (Ioi (0:ℝ))) (hb : ∀ r, |g r| ≤ K) :
    Tendsto (fun s => Mean.eval φ (strip s g)/s) (𝓝[>] 0)
      (𝓝 (Mean.eval φ (fun x => g (radius x)/(2*radius x)))) := by
  let B := 2*π*(K*‖φ‖)
  have ht : Tendsto (fun s : ℝ => B*s^2) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using (h₀.pow 2).const_mul B
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  rw [Real.norm_eq_abs,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [mul_assoc B,← pow_succ]
  exact strip_eval h hg hi hi' hr hb hp

theorem difference (he : ∀ x, F x = g (radius x)) (hs : s ∈ Ioc (0:ℝ) 1) (x : Point 2) :
    future.indicator F (x-tick s) - future.indicator F x =
      (-s) * part F s x - strip s g x := by
  by_cases ht : s < x 0
  · have hx : x ∈ future := hs.1.trans ht
    have hn : x ∉ (fun y : Point 2 => y 0) ⁻¹' Ioc 0 s := fun h => ht.not_ge h.2
    rw [indicator_of_mem hx,indicator_of_mem ((before s x).mpr ht),strip,indicator_of_notMem hn,
      part,ite_eq_left (And.intro hs ht),sub_zero]
    have hp := hs.1
    field_simp
    ring
  rw [indicator_of_notMem (mt (before s x).mp ht),part,ite_eq_right (fun h => ht h.2),mul_zero,strip]
  by_cases hx : x ∈ future
  · have hm : x ∈ (fun y : Point 2 => y 0) ⁻¹' Ioc 0 s := ⟨hx,le_of_not_gt ht⟩
    rw [indicator_of_mem hx,indicator_of_mem hm,he x]
  have hn : x ∉ (fun y : Point 2 => y 0) ⁻¹' Ioc 0 s := fun h => hx h.1
  rw [indicator_of_notMem hx,indicator_of_notMem hn]

theorem derivative (hφ : Invariant φ)
    (h : Heat.Smooth d A C F) (hd : d ∈ Ioc (3/2:ℝ) 3) (hC : 0 < C)
    (hg : ∀ r, HasDerivAt g (q r) r) (he : ∀ x, F x = g (radius x))
    (hq : Measurable q) (hi : Integrable (fun x : Point 2 => q (radius x)))
    (h₁ : Integrable (fun x : Point 2 => g (radius x)))
    (h₂ : Integrable (fun x : Point 2 => g (radius x)/(2*radius x)))
    (hr : IntegrableOn (fun r => r*g r) (Ioi (0:ℝ))) (hb : ∀ r, |g r| ≤ K) :
    HasDerivWithinAt (fun s => Mean.eval φ (fun x => future.indicator F (x-tick s)) -
      Mean.eval φ (future.indicator F))
      (-(Mean.eval φ (fun x => q (radius x))/4 + Mean.eval φ (fun x => g (radius x)/(2*radius x))))
      (Ici 0) 0 := by
  have hF : Integrable (future.indicator F) := by
    rw [funext he]
    exact h₁.indicator (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun r => (hg r).continuousAt
  have hl := average_limit hφ h hd hC hg he hq hi
  have ht := strip_limit hφ hc h₁ h₂ hr hb
  apply HasDerivWithinAt.Ici_of_Ioi
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine (hl.add ht).neg.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  have hS : Integrable (fun x => future.indicator F (x-tick s)) :=
    (measurePreserving_sub_right volume _).integrable_comp_of_integrable hF
  have hP := part_integrable h hd hC s
  have hT := strip_integrable s h₁
  have h₃ := Mean.sub φ (show Integrable (fun x => -s*part F s x) from hP.const_mul _) hT
  rw [slope_def_field,sub_zero,tick_zero,show (fun x => future.indicator F (x-0)) = future.indicator F
    by simp,sub_self,sub_zero,← Mean.sub φ hS hF,funext (difference he hs),h₃,Mean.smul φ (-s) hP]
  have hp := hs.1
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice
