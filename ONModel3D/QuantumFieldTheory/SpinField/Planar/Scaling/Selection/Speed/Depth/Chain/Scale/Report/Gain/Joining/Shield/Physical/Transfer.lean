module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Shadows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Restart

/-! Transfer a bound on the actual finite stopped vector to any
observable of the later private rows. Both tables are read on the
same layout, including the unused rows of the restart. -/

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

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

local instance (priority := 2000) indexDecidable (L : Experiment.Layout m) :
    DecidableEq L.Index := fun x y => Classical.propDecidable (x = y)

local instance (priority := 2000) stopDecidable (A : Finset L.Index) :
    DecidableEq ↥A := fun x y => Classical.propDecidable (x = y)

local instance initialProbability :
    IsProbabilityMeasure (Raw.Weight.law (Λ := L.region) (W := L.State B U)
      (r.restart t p k hν).base) :=
  (r.restart t p k hν).base_prob

local instance priceProbability :
    IsProbabilityMeasure (Raw.Weight.law (Λ := L.region) (W := L.State B U)
      (r.restart t p k hν).weight) :=
  (r.restart t p k hν).weight_prob

def estimate (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (r r' : Experiment.Rows L B) (p : PricesAt B m Z) (k : ℕ)
    (D : Finset ↥Z) (A : Finset L.Index) (δ χ : ℝ) : Prop :=
  Weighted (ratio (r.restart t p k hν).base ((retain p D).tilt L b k) (p.tilt L b k))
    (law t A (r.restart t (retain p D) k hν).weight)
    (law t A (r'.restart t p k hν).base) δ χ

def transfer {Y : Type} [MeasurableSpace Y] {f : L.State B U → Y}
    (h : Partition A P S) (hs : Shared r r' S)
    (hp : ∀ z ∉ D, Covers P k z.val)
    (hf : senses b A S f)
    (hc : 0 ≤ C) (hw : ∀ z ∈ D, ∀ y, p.factor z y ∈ Set.Icc (exp (-C)) (exp C))
    (hd : 0 ≤ δ) (he : estimate hν t r r' p k D A δ χ) :
    Comparison (r.restart t p k hν).base (p.tilt L b k) (Raw.trial ν (r'.book t).law)
      (f ∘ Prod.snd) (f ∘ Prod.snd) χ where
  lower := (1/2:ℝ)^Z.card
  upper := (3/2:ℝ)^Z.card
  retained := (retain p D).tilt L b k
  I := ↥Z
  cells := D
  factor z x := p.factor z (L.word b k x.2 z.val)
  rate := C
  nonneg := hc
  removed := remove_price hw
  X := ↥A → B
  p := law t A (r.restart t (retain p D) k hν).weight
  q := law t A (r'.restart t p k hν).base
  common := by
    refine Ordered.Fence.observe (K := r.book t) (K' := r'.book t)
      (s := (retain p D).tilt L b k) h.fence h.fence
      (Raw.sample hν (r.rows t)).1 (Raw.sample hν (r'.rows t)).1
      (complete A (onto t)) rfl (h.shared hs) (retained_uses hp) ?_ ?_ hf
    · exact law_mean t A (r.restart t (retain p D) k hν).weight
    exact law_mean t A (r'.restart t p k hν).base
  ε := δ
  small := hd
  table := he

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
