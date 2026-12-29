module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Income
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The full power signal keeps the entire slope above its aperture.
This lets us pay for the short central arc before integrating over
the polygon angles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

variable {x a b u H K : ℝ} {j : ℕ}

open Solo (signal cap)

open UniqueCFT.Selection.WingMotion (charge_nonneg)
open Solo (q_measurable q_bound retain retain_measurable)
open Probe.Straight

variable {M ε v w : ℝ}

private theorem signal_le {f : ℝ → ℝ} (hs : StripEntropy S M) (he : 0 < ε)
    (hm : Measurable f) (hb : ∀ θ ∈ Ioo 0 (π/2), |f θ| ≤ 1)
    (hle : ∀ θ > 0, f θ ≤ Solo.q p ε θ) (s : ℝ) :
    signal S f s ≤ signal S (Solo.q p ε) s := by
  have hi := Solo.Profile.integrable hs (f := Solo.q p ε)
    (q_measurable measurable_const measurable_const measurable_id) (fun _ h => q_bound p he h) s
  refine setIntegral_mono_on (Solo.Profile.integrable hs hm hb s) hi measurableSet_Ioo ?_
  intro θ hθ
  exact mul_le_mul_of_nonneg_right (hle θ hθ.1)
    (mul_nonneg zero_le_two (charge_nonneg hs (exp_pos s)
      ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩))

theorem signal_mono (hs : StripEntropy S M) (hp : 0 < p) (he : ε ∈ Ioc (0:ℝ) 1) (s : ℝ) :
    signal S (Solo.q p 1) s ≤ signal S (Solo.q p ε) s := by
  refine signal_le hs he.1 (q_measurable measurable_const measurable_const measurable_id)
    (fun _ h => q_bound p one_pos h) ?_ s
  intro θ hθ
  exact min_le_min (rpow_le_rpow (div_nonneg hθ.le zero_le_one)
    (div_le_div_of_nonneg_left hθ.le he.1 he.2) hp.le) le_rfl

theorem slope_signal (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hp : 0 < p) (he : 0 < ε) (s : ℝ) :
    slope S ε s ≤ signal S (Solo.q p ε) s := by
  have hh := Solo.Reserve.retained S (mul_pos two_pos he) s
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hh
  rw [Side.slope_profile hs hf he.le,← hh]
  refine signal_le hs he (retain_measurable measurable_const measurable_id)
    (fun _ _ => by rw [retain]; split <;> norm_num) ?_ s
  intro θ hθ
  rw [retain,mul_div_cancel_left₀ _ two_ne_zero]
  split
  · rename_i h
    exact le_min (one_le_rpow ((one_le_div he).mpr h.le) hp.le) le_rfl
  exact le_min (rpow_nonneg (by positivity) _) zero_le_one

theorem core_signal (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hp : 0 < p) (he : 0 < ε) (he' : ε ≤ a) (hw : 0 < w) (hv : 2*w ≤ v)
    (s : ℝ) :
    Probe.Front.core S a w (exp s) ≤ 2 *
      (signal S (Solo.q p ε) s - arm S v s + loss S ε (2*w) s) := by
  have hw' := mul_pos two_pos hw
  have hh := core_secant hs he.le hw' s
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hh
  refine ((core_anti hs (exp_pos _) he.le he' hw.le).trans hh).trans ?_
  linarith only [slope_signal hs hf hp he s,arm_anti hs hw' hv s]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
