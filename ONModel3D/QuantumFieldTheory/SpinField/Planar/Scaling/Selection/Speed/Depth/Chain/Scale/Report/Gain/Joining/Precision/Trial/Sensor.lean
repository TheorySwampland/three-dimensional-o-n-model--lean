module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Volume

/-! The microscopic tilted table is a quotient of two signed
integrals over the original spins and independent sensor rows.
Only the numerator depends on the requested observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open LayerBridge.Exterior (read)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Joining.Experiment (Rows Layout Prices)
open scoped Classical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {L : Layout m}

def measureLeaf (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r : Rows L B) (f : (↥L.leaf → Word B m) → ℝ) :=
  ∫ σ, (Law.array fun z => Law.array fun d => r.sensor z d (read L.region σ)).mean f ∂ν.toMeasure

def priceLeaf (p : Prices L B) (y : ↥L.leaf → Word B m) := ∏ z, p.factor z (y z)

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    (r : Rows L B) (t : Balance.Track B ρ J b G) (p : Prices L B)
    (hν : IsFreeBoundaryState betaChi ν)

theorem input_mean (f : (↥L.leaf → Word B m) → ℝ) :
    (∑ w, Shield.Raw.marginal (r.volume t p hν).base w * f (L.leaf.restrict (L.input w))) =
      measureLeaf ν r f := by
  rw [bare_mean]
  exact integral_congr_ae (.of_forall fun σ => r.mean t f (read L.region σ))

theorem input_ratio (f : (↥L.leaf → Word B m) → ℝ) :
    (∑ w, (r.volume t p hν).experiment.mass w * f (L.leaf.restrict (L.input w))) =
      measureLeaf ν r (fun y => priceLeaf p y * f y) / measureLeaf ν r (priceLeaf p) := by
  refine (record_ratio (r.volume t p hν) (fun w => priceLeaf p (L.leaf.restrict (L.input w)))
      (fun _ => rfl) (fun w => f (L.leaf.restrict (L.input w)))).trans ?_
  exact congrArg₂ (· / ·) (input_mean r t p hν (fun y => priceLeaf p y * f y))
    (input_mean r t p hν (priceLeaf p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
