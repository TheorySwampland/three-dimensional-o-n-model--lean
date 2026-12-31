module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Restart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Tilt
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Tilt

/-! A common tilt before and after projection preserves the equality of
marginal observations. In particular the normalization factors coincide. -/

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

open LayerBridge.Exterior (read)
open Joining.Shield.Frontier.Letter (weight_mean)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a e : Volume ν B U m} {u : a.State → e.State}

structure Projects (a e : Volume ν B U m) (u : a.State → e.State) : Prop where
  ordinary : ∀ σ (f : e.State → ℝ),
    (a.book.law (read a.region σ)).mean (f ∘ u) = (e.book.law (read e.region σ)).mean f
  tilted : ∀ σ x, a.tilt.factor (read a.region σ,x) = e.tilt.factor (read e.region σ,u x)

namespace Projects

private theorem of_test {X Y : Type} [Fintype X] [Fintype Y]
    {p : X → ℝ} {q : Y → ℝ} {g : X → Y}
    (h : ∀ f : Y → ℝ, (∀ y, f y ∈ Set.Icc 0 1) →
      (∑ x, p x * f (g x)) = ∑ y, q y * f y) :
    Ports.Draws p q g := by
  have he : Trace.mass univ p g = q := by
    funext y
    simpa only [Trace.mass,sum_filter,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
      using h (fun x => if x = y then 1 else 0) (by intro x; split <;> simp)
  rw [← he]
  exact Growth.mass_draws _ _

omit [MeasurableSpace B] [MeasurableSpace U] [Nonempty B] [Nonempty U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
theorem weighted (h : Projects a e u) (f : e.State → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (∫ x, a.tilt.factor x * f (u x.2) ∂a.base.law) =
      ∫ x, e.tilt.factor x * f x.2 ∂e.base.law := by
  rw [weight_mean a.sample a.tilt.measurable a.tilt.upper
    (fun x => ⟨a.tilt.positive x,(a.tilt.bounds x).2⟩) (fun z => f (u z)) (fun _ => hf _),
    weight_mean e.sample e.tilt.measurable e.tilt.upper
      (fun x => ⟨e.tilt.positive x,(e.tilt.bounds x).2⟩) f hf]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [h.tilted]
  exact h.ordinary σ (fun x => e.tilt.factor (read e.region σ,x) * f x)

omit [MeasurableSpace B] [MeasurableSpace U] [Nonempty B] [Nonempty U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
theorem draws (h : Projects a e u) :
    Ports.Draws a.experiment.mass e.experiment.mass u := by
  have ht : (∫ x, a.tilt.factor x ∂a.base.law) = ∫ x, e.tilt.factor x ∂e.base.law := by
    simpa only [mul_one] using h.weighted (fun _ => 1) (fun _ => by simp)
  have he (f : e.State → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
      (∑ x, a.experiment.mass x * f (u x)) = ∑ x, e.experiment.mass x * f x := by
    refine (a.display.law (fun x => f (u x))).symm.trans (Eq.trans ?_ (e.display.law f))
    rw [integral_tilted,integral_tilted]
    simp only [Real.exp_log (a.tilt.positive _),Real.exp_log (e.tilt.positive _),
      smul_eq_mul,div_mul_eq_mul_div,integral_div,h.weighted f hf,ht]
  exact of_test he

end Projects

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
