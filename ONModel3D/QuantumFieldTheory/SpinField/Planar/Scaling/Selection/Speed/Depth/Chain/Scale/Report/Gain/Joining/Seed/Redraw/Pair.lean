module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Surrogate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform bound on the finite log ratios uncaps the integrated
positive part. No mass normalization of the local coupling is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Finset MeasureTheory Reference
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (excess excess_mean loss_nonneg loss_test clip_test)
open Real (exp log)
open scoped Classical


variable {A Ω : Type} [Nonempty A] [MeasurableSpace Ω] {r R n : ℕ} {M : ℝ}

namespace Redraw

private theorem uncap {u v b K : ℝ} (hK : 1 ≤ K) (hu : u - b ≤ K) :
    max 0 (v-b) ≤ |u-v| + K * Reflect.Trial.excess (u-b) := by
  have hn := mul_nonneg (zero_le_one.trans hK) (Reflect.Trial.excess_nonneg (u-b))
  refine max_le (add_nonneg (abs_nonneg _) hn) ?_
  have ht : u-b ≤ K * Reflect.Trial.excess (u-b) := by
    rcases le_total 1 (u-b) with h|h
    · rw [Reflect.Trial.excess,min_eq_left h,max_eq_right zero_le_one,mul_one]
      exact hu
    refine le_trans ?_ (le_mul_of_one_le_left (Reflect.Trial.excess_nonneg _) hK)
    rw [Reflect.Trial.excess,min_eq_right h]
    exact le_max_right _ _
  linarith only [ht,neg_le_abs (u-v)]

private theorem factor {U V W B K : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W)
    (hb : 1 ≤ B) (hK : 2*B ≤ K) :
    U + (2*B*(V+W)+V) + K*(2*(1+2*(2*B))*(U+(V+W))) ≤
      8*K^2*(U+(V+W)) := by
  have hn : 0 ≤ U+(V+W) := by positivity
  have h₁ : U + (2*B*(V+W)+V) ≤ 2*K*(U+(V+W)) := by
    have h₀ := mul_nonneg (sub_nonneg.mpr (show 1 ≤ 2*B by linarith only [hb])) hu
    have h₂ := mul_le_mul_of_nonneg_right hK hn
    linarith only [h₀,h₂,hu,hv,hw,mul_nonneg (sub_nonneg.mpr hb) (add_nonneg hv hw)]
  have h₃ : 2*(1+2*(2*B)) ≤ 6*K := by linarith only [hb,hK]
  have hk : 1 ≤ K := by linarith only [hb,hK]
  have hp : 0 ≤ K := zero_le_one.trans hk
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ hn) hp
  have h₅ := mul_le_mul_of_nonneg_right (le_self_pow₀ hk two_ne_zero) hn
  linarith only [h₁,h₄,h₅]

variable {w : Redraw A Ω r n R M} {q : Word A R → ℝ} {x z : Word A R} {K : ℝ}

theorem calibration_nonneg (w : Redraw A Ω r n R M) (z : Word A R) :
    0 ≤ w.calibration z := integral_nonneg fun _ => loss_nonneg _

theorem Exact.pair (h : w.Exact q) (hp : ∀ y, 0 < q y) (hM : 1 ≤ size n M)
    (hK : 2*size n M ≤ K) (hx : agrees r x z)
    (hl : 2*size n M - log (q x/q z) ≤ K) (P : Site → Word A R → ℝ) :
    max 0 ((∑ i ∈ box n, P i x) - (∑ i ∈ box n, P i z) - log (q x/q z)) ≤
      8*K^2*(w.total P (w.draw x z) x + (w.total P (w.post z) z + w.calibration z)) := by
  have hm := zero_le_one.trans hM
  have hk : 1 ≤ K := by linarith only [hM,hK]
  have hs := w.surrogate_test x z hm
  have hu := ((le_abs_self _).trans (hs.mean (w.draw x z).toMeasure))
  have hb := excess_mean (by positivity) hs (w.exp_measurable x z) (div_pos (hp x) (hp z)) (h x z hx)
  refine (uncap hk ((sub_le_sub hu le_rfl).trans hl)).trans ?_
  refine le_trans ?_ (factor (w.total_nonneg P (w.draw x z) x)
    (w.total_nonneg P (w.post z) z) (w.calibration_nonneg z) hM hK)
  refine add_le_add (w.surrogate_mean P hM hx) (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (zero_le_one.trans hk))
  exact (w.surrogate_loss hm hx).trans (add_le_add (w.fault_le P _ _)
    (add_le_add (w.fault_le P _ _) le_rfl))

end Redraw
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
