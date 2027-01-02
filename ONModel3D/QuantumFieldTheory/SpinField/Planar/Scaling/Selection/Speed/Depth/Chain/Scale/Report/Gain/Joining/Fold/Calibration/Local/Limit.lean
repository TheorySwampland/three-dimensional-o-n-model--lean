module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Local.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Box.Restricted

/-! Realize the restricted chart estimate on the same measured family used for the density and detector. -/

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

open Shield.Frontier.Letter (Register)
open Meet.Taylor (table)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {X : Type} {L M : ℕ} {η C F : ℝ} {q : Letters B} {hq : Trace.Strict q}

include a he h ht hp hc in
theorem Restricted.actual (hz : Restricted X T s J b K hq L M η C F) :
    RestrictedActual X (atTop.curry atTop) (f.trial t) hq L M η C (F+1) := by
  apply restricted_of_nested
  intro i S hbox hS hi g hg
  obtain ⟨N,hN,x,z,hl,hx,hz⟩ := hz i S hbox hS hi g hg
  refine ⟨x,z,hl,?_,hz⟩
  have hu := chart_limit a he h ht hp hc i hN hg
  have hf : Tendsto Prod.fst ((atTop : Filter ℕ).curry (atTop : Filter ℕ)) atTop :=
    tendsto_fst.mono_left curry_le_prod
  simpa only [Function.comp_def,sub_add_sub_cancel,add_zero] using hu.add (hx.comp hf)

theorem Restricted.private_chart (t : Balance.Track B ρ J b G)
    (hz : Restricted X T s ρ.kernel id K hq L M η C F) :
    Restricted X T s J b K hq L M η C F := by
  intro i S hbox hS hi g hg
  obtain ⟨n,hn,x,z,hz,hx,hl⟩ := hz i S hbox hS hi g hg
  refine ⟨n,hn,x,z,hz,?_,hl⟩
  simp_rw [chart_kernel t]
  exact hx

include a he h ht hp hc in
theorem Restricted.observable (hz : Restricted X T s ρ.kernel id K hq L M η C F) :
    RestrictedActual X (atTop.curry atTop) (f.trial t) hq L M η C (F+1) :=
  Restricted.actual a he h ht hp hc (hz.private_chart t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
