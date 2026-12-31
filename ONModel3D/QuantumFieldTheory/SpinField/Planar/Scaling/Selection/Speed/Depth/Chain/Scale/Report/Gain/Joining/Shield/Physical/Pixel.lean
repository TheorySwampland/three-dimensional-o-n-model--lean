module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Stack

/-! The raw pixel variant needs no subtree calculation. The
initial sensor coordinates are independent at fixed spins and all
later private rows disappear on marginalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Balance (Image attach attach_mean)
open Layer.Sensor (parent)
open LayerBridge.Exterior (read)

attribute [local instance 2000] indexDecidable

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : ↥L.nodes}
    {η : Pattern 2 L.region}

variable {I : Type} [Fintype I] [DecidableEq I]
    {θ : I → (↥L.leaf × ↥(box m))}

theorem sensor_mean (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (η : Pattern 2 L.region) (h : Function.Injective θ) (f : (I → B) → ℝ) :
    ((r.book t).law η).mean (fun w => f (fun i => w (.inl (θ i)))) =
      (Law.array (fun i => r.sensor (θ i).1 (θ i).2 η)).mean f := by
  let K := r.book t
  let P i := r.sensor (θ i).1 (θ i).2 η
  let K' : Ordered L.Index (L.letter B U) Unit :=
    ⟨K.level,fun j _ => K.kernel j η,fun j _ => K.earlier j η⟩
  let x (w : L.State B U) (i : I) : B := w (.inl (θ i))
  let a : Growth.Row K' 0 x (fun _ => P) :=
    ⟨⟨fun i => .inl (θ i),fun _ _ he => h (Sum.inl.inj he)⟩,fun _ => rfl,fun _ v => v,
      fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  have ht := Growth.predict_row a () (fun _ z => f z) (fun _ _ _ => rfl)
  rw [Law.mean_const] at ht
  exact ht

theorem pixel_array (hν : IsFreeBoundaryState betaChi ν)
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (h : Function.Injective θ) {Q : SpinConfiguration 2 → I → Law B}
    (hp : ∀ σ i, r.sensor (θ i).1 (θ i).2 (read L.region σ) = Q σ i)
    {f : Pattern 2 L.region × (I → B) → ℝ} (hf : Bounded f) :
    (∫ x, f (x.1,fun i => x.2 (.inl (θ i))) ∂Raw.trial ν (r.book t).law) =
      ∫ σ, (Law.array (Q σ)).mean (fun y => f (read L.region σ,y)) ∂ν.toMeasure := by
  let a (x : L.State B U) (i : I) : B := x (.inl (θ i))
  have hm : Measurable a := measurable_of_finite _
  refine ((Raw.sample hν (r.rows t)).1.mean (fun x => f (x.1,a x.2))
    ⟨hf.measurable.comp (measurable_fst.prodMk (hm.comp measurable_snd)),
      fun _ => hf.lower _,fun _ => hf.upper _⟩).trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  refine (sensor_mean t r (read L.region σ) h (fun y => f (read L.region σ,y))).trans ?_
  rw [funext (hp σ)]

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
