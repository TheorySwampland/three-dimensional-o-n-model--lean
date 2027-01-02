module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Permit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Half
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Fix the two prices at a common depth, allowing arbitrary accuracy for the volume-weighted column. The sensor and every insertion center may be chosen later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate

open Critical Filter MeasureTheory Network
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget OnTime)
open Real (exp)

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C₀ b₀ M σ H β : ℝ} {B k l : ℕ}

structure Schedule (a : Fund ν b D₀ A₀ C₀ b₀ B) (t : Budget a.u k l 2 σ)
    (m N j : ℕ) (G Z β H A₂ M : ℝ) : Prop where
  timely : OnTime a t G Z G j
  allowance : G * ((j:ℝ)^(4*N+8))^(-β) ≤ a.η/2
  permit : Column.Permit (Live.half a) m j σ H A₂ (M+1)
  absorb : exp (-M*j) + exp (σ*j) ≤ exp (4*σ*j)

theorem schedule (a : Fund ν b D₀ A₀ C₀ b₀ B) (t : Budget a.u k l 2 σ)
    (m N : ℕ) (G Z H : ℝ) (hβ : 0 < β) (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (hM : 0 ≤ M) :
    ∀ᶠ j : ℕ in atTop, Schedule a t m N j G Z β H
      (Column.request (Live.half a) m σ H (M+1)) M := by
  have hl : σ < 2 := hσ.2.trans (by norm_num)
  filter_upwards [Clock.on_time (p := a) t zero_lt_two hl G Z G,
    Live.allowance a G hβ (by omega : 1 ≤ 4*N+8),
    Column.permits (Live.half a) m σ H (M+1),
    Lag.Band.factor (show σ < 4*σ by linarith only [hσ.1]) zero_lt_one 2]
    with j ht he hp ha
  refine ⟨ht,he,hp,?_⟩
  have hx : exp (-M*j) ≤ exp (σ*j) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ((neg_nonpos.mpr hM).trans hσ.1.le) (Nat.cast_nonneg _))
  rw [two_mul,one_mul] at ha
  exact (add_le_add hx le_rfl).trans ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
