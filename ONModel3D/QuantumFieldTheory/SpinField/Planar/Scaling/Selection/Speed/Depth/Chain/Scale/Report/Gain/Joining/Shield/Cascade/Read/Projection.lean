module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Stops
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Neutral

/-! The positive tilt of the restarted sample reads the coarse input through the original embedding. The tower above it has the same priced quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (PricesAt)
open Experiment.Reading (regroup)
open Physical.Window (region)
open scoped Classical Topology

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L R : Experiment.Layout m} {r : Experiment.Rows L B} {v : Experiment.Rows R B}
    {Z : Finset Site} {k : ℕ} {e : Experiment.Extends L R k}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem restart_projection (hν : IsFreeBoundaryState betaChi ν)
    (t : Balance.Track B ρ J b G) (hr : R.Separate) (he : Window.Projects ρ e r v)
    (p : PricesAt B m Z) (hz : Z ⊆ L.leaf) (f : (L.Index → B) → ℝ) :
    (∫ x, f (extract b (e.project b x.2)) ∂(v.restart t p k hν).weight.law) =
      Window.draw ν t r ((fun y => rawCost p hz y * f y) ∘ extract b) /
        Window.draw ν t r (rawCost p hz ∘ extract b) := by
  let a := v.restart t p k hν
  let g := fun x => extract b (e.project b x)
  have heq (x : R.State B U) : Window.price p b k x = rawCost p hz (g x) := by
    refine prod_congr rfl (fun z _ => congrArg (p.factor z) ?_)
    exact (e.input x (hz z.property)).symm.trans (L.input_eq _ (hz z.property))
  have hd : (∫ x, a.tilt.factor x ∂a.base.law) = Window.draw ν t r (rawCost p hz ∘ extract b) :=
    (Window.original hν t v p k (Window.price p b k)).trans
      (he.draw_eq hr t _ _ heq)
  have hn : (∫ x, a.tilt.factor x * f (g x.2) ∂a.base.law) =
      Window.draw ν t r ((fun y => rawCost p hz y * f y) ∘ extract b) :=
    (Window.original hν t v p k (fun x => Window.price p b k x * f (g x))).trans
      (he.draw_eq hr t _ _ (fun x => congrArg (· * f (g x)) (heq x)))
  change (∫ x, f (g x.2) ∂(a.tilt.weight a.base).law) = _
  rw [a.tilt.law,integral_tilted]
  simp only [Real.exp_log (a.tilt.positive _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  rw [hn,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
