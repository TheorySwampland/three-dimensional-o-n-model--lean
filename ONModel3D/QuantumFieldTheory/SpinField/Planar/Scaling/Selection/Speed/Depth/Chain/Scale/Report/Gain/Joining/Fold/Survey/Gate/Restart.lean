module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Pullback

/-! Use one restart for all requested positions. Integrating over the unpriced part leaves each local observation and their product unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Frontier (Bounded reading moment)
open Precision.Portion (Moment)
open Growth.Private (Volume)
open Reference Reflect.Readout
open scoped Classical Topology

variable {A U I : Type} [Fintype A] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {v : Volume ν A U m} {n i : ℕ} {R : I → Set (QFTInfra.Foundation.Point 2)}
    {κ δ r : ℝ}

open Carrier
open Recovery.Letter (Word)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : I → Finset Site} {g : I → (Site → A) → ℝ} {S : Finset Site}
    {Y : (Site → A) → ℝ} {q : Letters A} {p : ℕ → Letters A}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Carrier.Balance (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
variable [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {o : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {t : Carrier.Balance.Track A o J b G}
    {L : Experiment.Layout m} {a : Experiment.Rows L A}
    {price : Experiment.Prices L A} {hν : IsFreeBoundaryState NonGaussian.betaChi ν}

set_option maxHeartbeats 950000 in
theorem restart (h : Experiment.Restart a o.kernel)
    (hS : ∀ z ∈ S, (i,z) ∈ L.nodes) :
    Agrees (a.volume t price hν) (h.volume t price hν) i S := by
  intro Y hY
  let p := a.volume t price hν
  let v := h.volume t price hν
  have hd : Ports.Draws v.experiment.mass p.experiment.mass (h.embedding.project b) :=
    (h.embedding.projects t price hν h.separate h.copies h.agrees).draws
  have he (x : v.State) : Y (p.observe i (h.embedding.project b x)) = Y (v.observe i x) :=
    hY.support fun z hz => congrArg b (h.embedding.atom x (hS z hz))
  refine ((display p.weight).law (fun x => Y (p.observe i x))).trans ?_
  refine (hd (fun x => Y (p.observe i x))).symm.trans ?_
  refine Eq.trans ?_ ((display v.weight).law (fun x => Y (v.observe i x))).symm
  exact sum_congr rfl fun x _ => congrArg (v.experiment.mass x * ·) (he x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
