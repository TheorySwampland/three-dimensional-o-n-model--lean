module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the actual process through the inner sample limit, on the very same calibrated path and private records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed

open Finset Filter Reference Carrier MeasureTheory
open Shield.Frontier.Letter (Register)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Meet.Taylor (table)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation (Tilt Positive Approximates)
open Real (exp)
open scoped Classical Topology

set_option maxHeartbeats 1100000

open Meet.Terminal (rule)
open Recovery.Letter.Restart.Symmetry (Group3)

variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m N L M : ℕ} {T : ℕ → Tilt (Word B m)} {s C η : ℝ} {q : Letters B}
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Balance.Track B ρ J b G}
    {hq : Trace.Strict q} {p : ℕ → Letters B}
    {X : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {f : Joining.Experiment.Family (ℕ × ℕ) B ν m}
    {β : Group3 →* Equiv.Perm B} {K : Channel (width m) B} {hc : Meet.Mixing.Interior K}
    {D₀ κ : ℝ} {c : Calibration.Series β hc N D₀}
    {u : ∀ j, ℕ → (f.trial t j).State → Site → U}
local notation "K₀" => (fun i => rule (c.interior i) 0)

theorem Approximation.observable
    (h : Approximation X T s ρ.kernel K₀ hq L M C)
    (hm : 1 < (width m:ℝ)) (hM : 0 < M)
    (hC : 0 ≤ C) (hη : 0 < η) (hcap : 2*L*C*η ≤ 1)
    (a : ∀ j, (f.volume t j).Readings)
    (he : f.Expands (atTop.curry atTop))
    (ha : Approximates T (fun j => (f.volume t j).unweighted))
    (ht : Joining.Experiment.Priced f T s)
    (hp : ∀ᶠ n in atTop, Positive (T n) s)
    (hw : Growth.Private.Path (atTop.curry atTop) (f.trial t) t u c p κ) :
    Contact.Words atTop p q := by
  refine h.words hm hM hC hη hcap fun i S N hN g hg => ?_
  have h₀ := chart_limit a he ha ht hp hw.prepared i hN hg
  simp_rw [chart_kernel t] at h₀
  have hl : Tendsto (fun j : ℕ × ℕ => Precision.chart (T j.1) s ρ.kernel id K₀ i (inside hN g))
      (atTop.curry atTop) (𝓝 (∑ x, entries (p i) S x * g x)) := by
    have hv : Tendsto (fun j => sample (f.trial t j) i S g)
        (atTop.curry atTop) (𝓝 (∑ x, entries (p i) S x * g x)) := hw.cylinder i S g
    simpa only [sub_sub_cancel,sub_zero] using hv.sub h₀
  intro S' hS'
  have hh := eventually_curry_iff.mp (hl.eventually hS')
  exact hh.mono fun _ h' => h'.exists.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed
end
