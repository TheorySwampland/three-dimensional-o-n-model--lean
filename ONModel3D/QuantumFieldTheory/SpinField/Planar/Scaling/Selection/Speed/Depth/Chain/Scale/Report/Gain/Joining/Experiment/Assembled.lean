module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Costs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Installed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Stages

/-! Install the calibrated rows and apply all five screens on the same
finite samples. The comparison budget is needed only on its smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {D : ι → ℕ → Site → Word A m → Law A}

open History (Stage)
open Joining.Projection (costAt)
open Joining.Shield.Layer (Target)
variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Balance.Track A r J b G}
    {L₀ : ℕ} {d E : ℝ} {hν : IsFreeBoundaryState betaChi ν}
    {y : ∀ j, Profile ν r κ η (u j).depth}

open Spectrum (Base)
open History (Disclosure)
open Meet.Terminal (rule)
variable {a : Rates} {Q : Letters A} {K : Channel (width m) A}
    {x : Base β K Q} {z : Calibration.Series β x.interior N a.H}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q₀ : Law A} {n : ℕ} {F₀ δ : ℝ} {Z : Calibration.Adjustment A V m n}
    {h₀ : Capacity x.interior F₀ δ a.H} {e : Installed h₀ Z q₀ β N l}

theorem Installed.admits [l.NeBot] (e : Installed h₀ Z q₀ β N l)
    (hN : a.M ≤ N) (hr : r.kernel = rule x.interior 0)
    (hs : Disclosure (b ∘ Prod.snd) s) (hb : Profile.Boxes u y l)
    (ht : ∀ g S, ∀ᶠ j in l, (u j).Symmetry β r.kernel g S)
    (hw : Seeded (Sample.family r.kernel u hν e.rules) l t a.seed)
    (hd : Profile.Trimmed u y l hν t e.rules s a.depth a.d a.E)
    {X : Type} {R F : ℝ} (hR : a.η ≤ R) (hF : a.F = F+1)
    (hp : Precision.Actual X l ((Sample.family r.kernel u hν e.rules).trial t) x.strict
      a.L (a.M+1) R a.C (F+1)) :
    Admits a ν β K t s Q := by
  refine ⟨x,ι,l,inferInstance,Sample.family r.kernel u hν e.rules,N,hN,e.series,
    hb.expands hν _,Sample.turns hν _ x.interior hr x.respects ht,e.calibrated,hw,
    hd.screens hb hs,X,?_⟩
  rw [hF]
  exact fun i S hS hi => hp i S hS (hi.trans hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
