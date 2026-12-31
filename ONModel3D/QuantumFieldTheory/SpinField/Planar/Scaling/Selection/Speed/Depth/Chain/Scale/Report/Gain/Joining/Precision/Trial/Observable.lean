module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Sequence

/-! The chart to expand can use the public first-step letter
law. The private record need only be supplied when recovering
the actual experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Filter Reference Carrier MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt Positive Approximates Tilted)
open scoped Classical Topology

variable {B U : Type} [Fintype B] {m N : ℕ}
    [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Balance.Track B ρ J b G}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : ℕ → Tilt (Word B m)} {s : ℝ} {K : ℕ → Word B m → Law B}

variable {f : Joining.Experiment.Family (ℕ × ℕ) B ν m}
    (a : ∀ j, (f.volume t j).Readings)
    (he : f.Expands (atTop.curry atTop))
    (h : Approximates T (fun j => (f.volume t j).unweighted))
    (ht : Joining.Experiment.Priced f T s)
    (hp : ∀ᶠ n in atTop, Positive (T n) s)
    (hc : Growth.Prepared (atTop.curry atTop) (f.trial t) K)

variable {X : Type} {L M : ℕ} {η C F : ℝ} {q : Letters B} {hq : Trace.Strict q}

theorem response_kernel (t : Balance.Track B ρ J b G) (g : Word B N → ℝ) :
    response J b g = response ρ.kernel id g := by
  funext y
  exact (Balance.batch_image t.channel ((box N).restrict y)).mean g

theorem chart_kernel (t : Balance.Track B ρ J b G) (Z : Tilt (Word B m))
    (s : ℝ) (K : ℕ → Word B m → Law B) (i : ℕ) (g : Word B N → ℝ) :
    chart Z s J b K i g = chart Z s ρ.kernel id K i g := by
  rw [chart,chart,response_kernel t]

theorem Charts.private_chart (t : Balance.Track B ρ J b G)
    (hz : Charts X T s ρ.kernel id K hq L M η C F) :
    Charts X T s J b K hq L M η C F := by
  intro i S hS hi g hg
  obtain ⟨n,hn,x,z,hz,hx,hl⟩ := hz i S hS hi g hg
  refine ⟨n,hn,x,z,hz,?_,hl⟩
  simp_rw [chart_kernel t]
  exact hx

include a he h ht hp hc in
theorem Charts.observable (hz : Charts X T s ρ.kernel id K hq L M η C F) :
    Actual X (atTop.curry atTop) (f.trial t) hq L M η C (F+1) :=
  Charts.actual a he h ht hp hc (hz.private_chart t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
