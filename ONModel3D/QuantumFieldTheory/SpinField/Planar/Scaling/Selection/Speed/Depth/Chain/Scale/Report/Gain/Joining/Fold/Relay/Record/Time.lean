module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Pay for every stop and for the last exchange on one eventual interval at each prescribed coefficient rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Critical Filter Network MeasureTheory
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget OnTime)
open Real (exp log)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C b₀ M σ G Z β H τ A₂ ψ «λ₀» : ℝ} {B j k l m d : ℕ}
    {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l M σ}

theorem request_large (a : Fund ν b D₀ A₀ C b₀ B) (m : ℕ) (hσ : 0 < σ) (hH : 0 ≤ H) :
    1 ≤ request a m σ H := by
  have hv : 0 ≤ radiusCost m :=
    mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr (width_pos m)))
  unfold request Raw.request Raw.accuracy
  linarith only [hv,hσ,mul_nonneg (Nat.cast_nonneg (α := ℝ) a.u.l) hH]

theorem scheduled (t : Budget a.u k l M σ) (m d : ℕ) (G Z : ℝ)
    (hH : 0 ≤ H) (hσ : 0 < σ) (hβ : 0 < β) (hd : 0 < d) (hψ : 4*σ < ψ)
    (hM : σ < M) («hλ» : 4*σ < «λ₀») :
    ∀ᶠ j : ℕ in atTop, Schedule a t m d j G Z β H (request a m σ H) ψ «λ₀» := by
  have hh := Clock.limit (ticket (a := a) t) a.c G Z hσ hβ hd
  have hρ := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) 3) a.a.pos.le
  have h₁ := Lag.Band.debit κ k hρ a.decay (by linarith only [hσ,hψ] : 0 < ψ)
    (by positivity : 0 ≤ 4*σ) hψ (Clock.price_nonneg (ticket (a := a) t) a.c G Z σ β d) hh
  filter_upwards [Clock.on_time (p := a) t (hσ.trans hM) hM G Z G,permits a m σ H,
    allowance (a := a) t hσ d,hh.eventually_lt_const zero_lt_one,h₁,
    Lag.Band.factor «hλ» zero_lt_one 2,
    Lag.Band.factor (by linarith only [hσ,«hλ»] : σ < «λ₀») zero_lt_one (lastCost a)]
    with j ht hp hb hz hq hl hn
  refine ⟨ht,hp,request_large a m hσ hH,hb,hz.le,?_,?_,hq⟩
  · simpa only [two_mul,one_mul] using hl
  simpa only [one_mul,mul_comm (lastCost a)] using hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
