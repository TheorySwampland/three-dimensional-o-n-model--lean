module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Projection

/-! Removing the unpriced levels gives the original weighted private law.
Any screen formulated on the enlarged record descends through the same projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

variable {R : Layout m} {k : ℕ} {r : Rows L B} {v : Rows R B}
    {t : Balance.Track B ρ J b G} {h : Extends L R k}


open LayerBridge.Exterior (read)

def Prices.atLayer (p : Prices L B) : PricesAt B m L.leaf :=
  ⟨p.factor,p.bounds⟩

namespace Extends

variable (h : Extends L R k) (t : Balance.Track B ρ J b G)
    (p : Prices L B) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)

theorem projects (hl : R.Separate) (c : Copies h r v ρ.kernel)
    (hc : ∀ σ, Agrees L k ρ.kernel r v (read L.region σ) (read R.region σ)) :
    Projects (v.restart t p.atLayer k hν) (r.volume t p hν) (h.project b) := by
  refine ⟨fun σ f => h.mean t hl (hc σ) c f,?_⟩
  intro σ x
  change p.value (R.word b k x) = p.value (L.input (h.project b x))
  exact prod_congr rfl fun z _ => congrArg (p.factor z) (h.input x z.property).symm

theorem deep (hl : R.Separate) (c : Copies h r v ρ.kernel)
    (hc : ∀ σ, Agrees L k ρ.kernel r v (read L.region σ) (read R.region σ))
    {P : Ports (v.restart t p.atLayer k hν).State} {Q : Ports (r.volume t p hν).State}
    {z : Site} {w n : ℕ} {E : ℝ}
    (hd : Deep (v.restart t p.atLayer k hν).experiment.mass P z w n E)
    (hp : P.Projects Q (h.project b)) :
    Deep (r.volume t p hν).experiment.mass Q z w n E :=
  hd.project (h.projects t p hν hl c hc).draws hp

end Extends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
