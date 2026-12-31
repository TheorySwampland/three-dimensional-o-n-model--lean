module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Factors
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Fence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Restart

/-! Realize the incidence and weight identities on the very same
restarted volume that supplies the private marginal. -/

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



open StatisticalMechanics NonGaussian Reference Carrier MeasureTheory
open UniqueCFT.Report (Law)
open Experiment (Rows PricesAt)
open Frontier.Letter.Physical (row_eq feed_succ)
open Raw.Exchange (Carries original_carries tilt_carries)
open scoped ENNReal

variable {σ : Sensor L} {Z : Finset Site} {k : ℕ}

namespace Sensor

def slot (h : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) : ↥Z ↪ L.Index where
  toFun z := .inr ⟨(k+1,z.val),h _ z.property⟩
  inj' _ _ he := Subtype.ext (congrArg Prod.snd (congrArg Subtype.val (Sum.inr.inj he)))

variable [Nonempty U]

def price (p : PricesAt B m Z) (b : U → B) (k : ℕ)
    (z : ↥Z) (x : Draw L.region (L.State B U)) := p.factor z (L.word b k x.2 z.val)

theorem price_eq (σ : Sensor L) (p : PricesAt B m Z) (b : U → B)
    (h : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (z : ↥Z) (x y) (he : (board σ b).Inputs (slot h z) x y) :
    price p b k z x = price p b k z y := by
  have hf := feed_eq (z := ⟨(k+1,z.val),h _ z.property⟩) he
  rw [feed_succ,feed_succ] at hf
  exact congrArg (p.factor z) hf

variable [Fintype B] [Fintype U] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (r : Rows L B) (t : Balance.Track B ρ J b G)
    (p : PricesAt B m Z) (hν : IsFreeBoundaryState betaChi ν)

def Reads (σ : Sensor L) (r : Rows L B) :=
  ∀ z d (η ξ : Pattern 2 L.region), (∀ j : ↥L.region, j.val ∈ σ (z,d) → η j = ξ j) →
    r.sensor z d η = r.sensor z d ξ

theorem feeds (h : Reads σ r) : (board σ b).Feeds (r.book t) := by
  rintro (⟨z,d⟩|z) x y he
  · exact h z d x.1 y.1 he.raw
  exact row_eq (feed_eq he) _ _

variable (σ)

def scale (k : ℕ) :=
  let a := r.restart t p k hν
  ∫ z, a.tilt.factor z ∂a.base.law

def bias (h : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) : Bias (board σ b) :=
  Bias.factors (slot h) (price p b k) (scale r t p hν k) (price_eq σ p b h)

theorem base (k : ℕ) : Carries (r.restart t p k hν).base ν (r.book t) (fun _ => 1) :=
  original_carries ν (r.rows t)

theorem carries (h : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :
    Carries (r.restart t p k hν).weight ν (r.book t) (bias σ r t p hν h).weight := by
  let a := r.restart t p k hν
  have hp : 0 < scale r t p hν k := a.tilt.mean_pos a.base
  intro x
  refine (tilt_carries (base r t p hν k) a.tilt x).trans ?_
  apply congrArg
  refine (one_mul _).trans ?_
  exact (Bias.factors_weight (slot h) (price p b k) hp (price_eq σ p b h) x
    (fun z => (show (0:ℝ) ≤ 1/2 by norm_num).trans (p.bounds z _).1)).symm

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
