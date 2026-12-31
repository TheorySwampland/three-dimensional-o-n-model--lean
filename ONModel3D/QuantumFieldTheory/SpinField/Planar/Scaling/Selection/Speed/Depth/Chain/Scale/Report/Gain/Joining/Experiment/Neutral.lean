module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Sample.Experiment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Tilt

/-! A change to any later normalized rows preserves the whole microscopic
price and every cylinder probability of the tilted seed. -/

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
local instance (priority := 2000) indexDecidableLaw (L : Layout m) : DecidableEq L.Index :=
  fun x y => Classical.propDecidable (x = y)

namespace Rows

variable {r v : Rows L B} (t : Balance.Track B ρ J b G)
    (p : Prices L B) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)

omit [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
private theorem complete (w : L.State B U) (z : Site) :
    L.input (Extends.pad (U := U) (L := L) (L.leaf.restrict (L.input w))) z =
      L.input w z := by
  by_cases hz : z ∈ L.leaf
  · rw [L.input_eq _ hz]
    rfl
  simp only [Layout.input,dite_eq_right hz]

theorem same_mean (h : r.sensor = v.sensor) (η : Pattern 2 L.region)
    (g : (Site → Word B m) → ℝ) :
    ((r.book t).law η).mean (fun w => g (L.input w)) =
      ((v.book t).law η).mean (fun w => g (L.input w)) := by
  let f (y : ↥L.leaf → Word B m) := g (L.input (Extends.pad (U := U) (L := L) y))
  have ha := r.mean t f η
  rw [h,← v.mean t f η] at ha
  have hf (x : L.State B U) : f (L.leaf.restrict (L.input x)) = g (L.input x) :=
    congrArg g (funext (complete x))
  simpa only [hf] using ha

theorem same_integral (h : r.sensor = v.sensor)
    (g : (Site → Word B m) → ℝ) (hg : ∀ y, g y ∈ Set.Icc 0 1) :
    (∫ x, (r.volume t p hν).tilt.factor x * g ((r.volume t p hν).input x.2)
      ∂(r.volume t p hν).base.law) =
      ∫ x, (v.volume t p hν).tilt.factor x * g ((v.volume t p hν).input x.2)
        ∂(v.volume t p hν).base.law := by
  let a := r.volume t p hν
  let e := v.volume t p hν
  refine Eq.trans (weight_mean a.sample a.tilt.measurable a.tilt.upper
    (fun x => ⟨a.tilt.positive x,(a.tilt.bounds x).2⟩)
    (fun w => g (a.input w)) (fun _ => hg _)) ?_
  refine Eq.trans ?_ (weight_mean e.sample e.tilt.measurable e.tilt.upper
    (fun x => ⟨e.tilt.positive x,(e.tilt.bounds x).2⟩)
    (fun w => g (e.input w)) (fun _ => hg _)).symm
  exact integral_congr_ae (.of_forall fun σ =>
    same_mean t h (read L.region σ) (fun y => p.value y * g y))

theorem same_paid (h : r.sensor = v.sensor)
    (g : (Site → Word B m) → ℝ) (hg : ∀ y, g y ∈ Set.Icc 0 1) :
    (∫ x, g ((r.volume t p hν).input x.2) ∂(r.volume t p hν).weight.law) =
      ∫ x, g ((v.volume t p hν).input x.2) ∂(v.volume t p hν).weight.law := by
  let a := r.volume t p hν
  let e := v.volume t p hν
  have he : (∫ x, a.tilt.factor x ∂a.base.law) = ∫ x, e.tilt.factor x ∂e.base.law := by
    simpa only [mul_one] using same_integral t p hν h (fun _ => 1) (fun _ => by simp)
  change (∫ x, g (a.input x.2) ∂(a.tilt.weight a.base).law) =
      ∫ x, g (e.input x.2) ∂(e.tilt.weight e.base).law
  rw [a.tilt.law,e.tilt.law,integral_tilted,integral_tilted]
  simp only [Real.exp_log (a.tilt.positive _),Real.exp_log (e.tilt.positive _),
    smul_eq_mul,div_mul_eq_mul_div,integral_div,he]
  exact congrArg (· / ∫ x, e.tilt.factor x ∂e.base.law) (same_integral t p hν h g hg)

omit [Nonempty B] [Nonempty U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
private theorem event_value (e : Volume ν B U m) (i : Site) (n : ℕ) (x : Word (Word B m) n) :
    e.values i n x =
      ∫ z, (if (box n).restrict (Reference.shift i (e.input z.2)) = x then (1:ℝ) else 0)
        ∂e.weight.law := by
  refine Eq.trans ?_ ((Joining.Shield.Raw.display e.weight).law
    (fun w => if Seed.read e.input i n w = x then 1 else 0)).symm
  unfold Growth.Private.Volume.values
  refine sum_congr rfl fun w _ => ?_
  by_cases h : Seed.read e.input i n w = x <;> simp [h]
  rfl

theorem seed_law (h : r.sensor = v.sensor)
    (g : (r.volume t p hν).Readings) (g' : (v.volume t p hν).Readings) :
    ((r.volume t p hν).seed g).law = ((v.volume t p hν).seed g').law := by
  funext i n x
  exact (event_value _ i n x).trans ((same_paid t p hν h
    (fun y => if (box n).restrict (Reference.shift i y) = x then 1 else 0)
    (by intro y; split <;> simp)).trans (event_value _ i n x).symm)

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
