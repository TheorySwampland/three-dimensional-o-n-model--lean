module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Restart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Support

/-! Conditional on the spins, all disjoint mother records have
their actual product law. Projection through the canonical grade
therefore gives the positive array used in the mixed experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics
open Carrier MeasureTheory NonGaussian
open UniqueCFT.Report (Law)
open Experiment (Rows PricesAt Independent)
open Frontier.Letter.Physical (indexDecidable below below_closed below_pairwise mem_below
  independent originalAt daughterLaw feed_mean)
open Carrier.Balance (Image attach)
open LayerBridge.Exterior (read)
open Lottery (Table family full)

variable [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {N k ℓ : ℕ} {P : Recovery.Letter.Sensor (Word B m) 0 ℓ}
    {a : Stage (Word B m × U)} {δ : ℝ}

namespace Link

variable (g : Link P J a δ) (θ : ↥(box N) → ↥L.nodes) (b : U → B)

def project (x : L.State B U) (i : ↥(box N)) := g.view (parent b (θ i) x)

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem array (σ : SpinConfiguration 2) :
    Image (Law.array fun i : ↥(box N) => attach (P.read σ i.val) J)
      (full g.nextLaw g.tail (family g.source σ)) (fun x i => g.view (x i)) := by
  apply Independent.image
  intro f
  refine (Law.array_factor _ (fun i x => f i (g.view x))).trans ?_
  exact prod_congr rfl (fun i _ => g.mean _ _ _)

attribute [local instance 2000] indexDecidable

variable (r : Rows L B) (t : Balance.Track B ρ J b G)
    {Z : Finset Site} (p : PricesAt B m Z) (k : ℕ) (hν : IsFreeBoundaryState betaChi ν)

def actual (hl : L.Separate)
    (he : ∀ i j, (θ i).val.1 = (θ j).val.1) (hi : Function.Injective θ)
    (hr : ∀ i, originalAt ρ r (θ i))
    (hp : ∀ σ i, daughterLaw ρ.kernel r (read L.region σ) (θ i) = P.read σ i.val) :
    Table (r.restart t p k hν).base ν (g.project θ b) g.source g.nextLaw g.tail where
  law σ := (r.book t).law (read L.region σ)
  readout σ := by
    let z (i : ↥(box N)) : L.Index := .inr (θ i)
    have hz : Function.Injective z := fun _ _ h => hi (Sum.inr.inj h)
    have hj : ∀ i j, L.level (z i) = L.level (z j) := fun i j => congrArg Nat.succ (he i j)
    have hf (i : ↥(box N)) (f : Word B m → ℝ) :
        ((r.book t).law (read L.region σ)).mean (fun x => f (feed b x (θ i))) =
          (P.read σ i.val).mean f := by
      rw [feed_mean t r hl,hp]
    exact (independent (fun i => below_closed L (z i)) (below_pairwise hl hz hj)
      (fun i => mem_below.mpr (Below.self L (z i))) hr (Q := fun i => P.read σ i.val)
      (t := t) hf).image.comp (g.array σ)
  sample := (Raw.sample hν (r.rows t)).1.mean

end Link

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
