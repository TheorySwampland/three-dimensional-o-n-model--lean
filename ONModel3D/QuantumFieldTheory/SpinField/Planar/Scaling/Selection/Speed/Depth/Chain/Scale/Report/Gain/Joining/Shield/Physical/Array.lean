module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Parent

/-! A vector of parent records on disjoint closed subtrees has the
product law at fixed spins. Integrate this identity while retaining
the complete angular window in the test. -/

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

variable {I : Type} [Fintype I] {T : I → Finset L.Index} {θ : I → ↥L.nodes}

theorem independent (hc : ∀ i, Closed (T i))
    (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (ht : ∀ i, Sum.inr (θ i) ∈ T i)
    (hr : ∀ i, originalAt ρ r (θ i)) {Q : I → Law (Word B m)}
    (hp : ∀ i, ∀ f : Word B m → ℝ,
      ((r.book t).law η).mean (fun x => f (feed b x (θ i))) = (Q i).mean f) :
    Experiment.Independent ((r.book t).law η)
      (fun x i => parent b (θ i) x) (fun i => attach (Q i) J) := by
  intro g
  refine (Ordered.mean_product (K := r.book t) η univ T
    (fun i w => g i (parent b (θ i) w)) (fun i _ => (hc i).book) ?_
    (fun _ _ _ _ he => hd he)).trans (prod_congr rfl fun i _ => parent_mean (hr i) (hp i) _)
  intro i _ x y he
  exact congrArg (g i) (Prod.ext (funext fun d =>
    common (he _ (hc i _ (ht i) d))) (he _ (ht i)))

theorem parent_array [DecidableEq I] (hν : IsFreeBoundaryState betaChi ν)
    (hc : ∀ i, Closed (T i)) (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (ht : ∀ i, Sum.inr (θ i) ∈ T i)
    (hr : ∀ i, originalAt ρ r (θ i)) {Q : SpinConfiguration 2 → I → Law (Word B m)}
    (hp : ∀ σ i, ∀ f : Word B m → ℝ, ((r.book t).law (read L.region σ)).mean
      (fun x => f (feed b x (θ i))) = (Q σ i).mean f)
    {f : Pattern 2 L.region × (I → Word B m × U) → ℝ} (hf : Bounded f) :
    (∫ x, f (x.1,fun i => parent b (θ i) x.2) ∂Raw.trial ν (r.book t).law) =
      ∫ σ, (Law.array (fun i => attach (Q σ i) J)).mean
        (fun y => f (read L.region σ,y)) ∂ν.toMeasure := by
  let a (x : L.State B U) (i : I) := parent b (θ i) x
  have hm : Measurable a := measurable_of_finite _
  refine ((Raw.sample hν (r.rows t)).1.mean (fun x => f (x.1,a x.2))
    ⟨hf.measurable.comp (measurable_fst.prodMk (hm.comp measurable_snd)),
      fun _ => hf.lower _,fun _ => hf.upper _⟩).trans ?_
  exact integral_congr_ae (.of_forall fun σ =>
    (independent hc hd ht hr (hp σ)).image.mean (fun y => f (read L.region σ,y)))

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
