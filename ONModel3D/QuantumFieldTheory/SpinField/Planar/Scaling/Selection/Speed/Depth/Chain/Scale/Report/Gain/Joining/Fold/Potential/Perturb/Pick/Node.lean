module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Division
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Linarith

/-! Use a fixed positive dilation of the small parameter at a sampling node and return to the original time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick

open Finset Filter Reference
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Residual (Rep)
open Actual.Reverse (Cost)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : I → Letters A} {hh : ∀ i, Homogeneous (q i)} {S : I → ℕ}
    {l : Filter I} {y : I → ℝ}
    {V W : ∀ i, Hilbert (q i)} {G H : ∀ i, Reverse.Row A (S i)}
    {k n d : ℕ}

open Meet (window)
open Actual.Residual (slice)
open Asymptotics

theorem Accurate.restrict {f : Filter I} (h : Accurate l y hh S n V G) (hf : f ≤ l) :
    Accurate f y hh S n V G := by
  obtain ⟨j,hj,a,h₁⟩ := h.1
  refine ⟨⟨j,hj,a,h₁.filter_mono hf⟩,fun k hk => ?_⟩
  obtain ⟨e,he,b,hb,u,h₂⟩ := h.2 k hk
  exact ⟨e,he,b,hb,u,h₂.filter_mono hf⟩

variable {l₀ : Filter ℕ} {z : ℕ → ℝ} {c B : ℝ}

theorem positive (hy : PositiveScale l₀ z) (hc : 1 ≤ c) :
    PositiveScale l₀ (fun i => c*z i) :=
  ⟨hy.pos.mono fun _ hi => mul_pos (zero_lt_one.trans_le hc) hi,
    by simpa only [mul_zero] using hy.zero.const_mul c⟩

theorem smaller (hy : PositiveScale l₀ z) (hc : 1 ≤ c) :
    window (fun i => c*z i) =O[l₀] window z := by
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [hy.pos,(positive hy hc).large] with s hs h₀
  rw [Real.norm_of_nonneg (zero_le_one.trans h₀),window,Real.log_mul
    (zero_lt_one.trans_le hc).ne' hs.ne',window]
  linarith only [Real.log_nonneg hc]

theorem interior (hy : PositiveScale l₀ z) (hc : 1 ≤ c) (hB : 0 < B) :
    slice l₀ z B ≤ slice l₀ (fun i => c*z i) (2*B) := by
  refine le_inf (Residual.time_limit _ _ _).le_comap ?_
  apply le_principal_iff.mpr
  refine Residual.on_slice.mpr ?_
  filter_upwards [hy.pos,(positive hy hc).window_top.eventually_ge_atTop (Real.log c)]
    with s hs h₀ i hi
  have he : window z s ≤ 2*window (fun i => c*z i) s := by
    rw [window,Real.log_mul (zero_lt_one.trans_le hc).ne' hs.ne'] at h₀
    rw [window,window,Real.log_mul (zero_lt_one.trans_le hc).ne' hs.ne']
    linarith only [h₀]
  refine hi.trans ((mul_le_mul_of_nonneg_left he hB.le).trans_eq ?_)
  rw [← mul_assoc,mul_comm B]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick
end
