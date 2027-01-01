module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Convey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Fund

/-! Combine the actual weighted estimates, the raw price on all
unweighted queries and the projected sensor estimates on the
original top level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Rows Prices PricesAt Profile)
open Layer.Issue (source)
open Layer (Sensor Spot Pixel)
open NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open History (Disclosure)
open Passage.Cover (Canonical)
open Real (exp)
open Frontier.Letter.Physical (indexDecidable stopDecidable loss Tables)
attribute [local instance 2000] indexDecidable stopDecidable
variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m n k ℓ R R₁ v d t₀ r₀ : ℕ} {c χ κ η α δ β H z : ℝ}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)} {ρ : Tier.Route B (Word B m)}
    {s : List (History.Stage (Word B m × U))}
    {b : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {τ : Balance.Track B ρ J b G} {o : Shield.Lattice.Space} {Z : Finset Site}
    {L : Layout m} {σ : Sensor L} {p : PricesAt B m Z} {r : Rows L B}
    {hξ : IsFreeBoundaryState betaChi ξ} {y : Profile ξ ρ κ η k}

local notation "L₁" => L.grow (k+1)
variable {r₁ : Rows (L.grow (k+1)) B} {σ₁ : Sensor (L.grow (k+1))}
    {mask : Issue (L.grow (k+1)) s.length → Prop}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 (L.grow (k+1)).region × (L.grow (k+1)).State B U)
      (Pattern 2 (L.grow (k+1)).region × (L.grow (k+1)).State B U)]
local notation "A₀" => (r₁.restart τ p k hξ)

set_option maxHeartbeats 1500000 in
theorem spend (step : Choice (8*R) (ranks s.length (8*R)) t₀ α δ β)
    (hd : Jump m (8*R) (ranks s.length (8*R)) t₀ d)
    (f : Lattice.Source r₁ y k v (8*R) o σ₁)
    (ha : Lattice.Source.Fund (s := s) f hξ τ p mask (Zoom.ledger f.scene step mask k d)
      d r₀ c (exp (-(β*(8*R:ℕ)))) χ)
    (hc : Disclosure (b ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (ht : Frontier.Price ξ r₀ H z) (hz : 4*(((8*R:ℕ):ℝ)^δ/2) ≤ z)
    (he : exp (-(β*(8*R:ℕ))) ≤ exp (-H))
    (ch : Charge ξ η (8*R) (theta (8*R:ℕ)) (exp (-(β*(8*R:ℕ)))))
    (hg : Grant ξ r₀ (Frontier.Letter.Physical.loss c) χ (exp (-(β*(8*R:ℕ)))) (gain (8*R:ℕ) δ)
      ((1/2:ℝ)^Z.card) ((3/2:ℝ)^Z.card) 1 (Scene.dueAt s.length (8*R) t₀) 0 n)
    (hn : n+d ≤ k) :
    Renewed f.scene step mask d b (A₀).weight (A₀).base := by
  have hp := ha.priced
  have hh := ha.estimates hc hs ch hg
    (show k+1-k = 1 by omega) rfl (show n ≤ k+1+1-d by omega) (none_before f.scene step mask)
  unfold Zoom.ledger Scene.planAt at hh
  rw [show k+1-k = 1 by omega] at hh
  have h₁ : IsProbabilityMeasure (Raw.Weight.law (Λ := (L₁).region)
      (W := (L₁).State B U) (A₀).weight) := (A₀).weight_prob
  have h₂ : IsProbabilityMeasure (Raw.Weight.law (Λ := (L₁).region)
      (W := (L₁).State B U) (A₀).base) := (A₀).base_prob
  intro a hl hb hm I hI
  exact renew (mask₂ := mask) (s := s) (μ := (A₀).weight) (ν := (A₀).base)
    f.scene step hd ha.large
    (bias := σ₁.bias r₁ τ p hξ ha.sites)
    ⟨hp.tilted,hp.base,hp.scalar,fun i hi => hp.lower i (by
      rw [ha.pivot,show k+1-k = 1 by omega]; exact hi)⟩ hc hξ (Sensor.feeds r₁ τ f.reads) hh (A₀).sample ht hz he
    (fun i => f.hit τ p hξ d mask hc hs ch i.property.1) hl hb hm hI

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

/-! A restart only at the top price layer suffices. Use the raw
comparison on the original chart and spend the actual larger
budget on the same private law. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Rows Prices PricesAt Profile)
open Layer.Issue (source)
open Layer (Sensor Spot Pixel)
open NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open History (Disclosure)
open Passage.Cover (Canonical)
open Real (exp)
open Frontier.Letter.Physical (indexDecidable stopDecidable loss Tables)
attribute [local instance 2000] indexDecidable stopDecidable
variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m n k ℓ R R₁ v d t₀ r₀ : ℕ} {c χ κ η α δ β H z : ℝ}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)} {ρ : Tier.Route B (Word B m)}
    {s : List (History.Stage (Word B m × U))}
    {b : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {τ : Balance.Track B ρ J b G} {o : Shield.Lattice.Space} {Z : Finset Site}
    {L : Layout m} {σ : Sensor L} {p : PricesAt B m Z} {r : Rows L B}
    {hξ : IsFreeBoundaryState betaChi ξ} {y : Profile ξ ρ κ η k}

variable {r₁ : Rows (L.grow (k+1)) B} {σ₁ : Sensor (L.grow (k+1))}
    {mask : Issue (L.grow (k+1)) s.length → Prop}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 (L.grow (k+1)).region × (L.grow (k+1)).State B U)
      (Pattern 2 (L.grow (k+1)).region × (L.grow (k+1)).State B U)]
    {p₀ : Prices L B} {k' : ℕ} {α' : ℝ}
local notation "A₀" => (r₁.restart τ p₀.atLayer k hξ)
local notation "A" => (r.volume τ p₀ hξ)
local notation "w" => Layout.radius m y.scale (k+1)

set_option maxHeartbeats 1500000 in
theorem combine_products (step : Choice R₁ (ranks s.length R₁) t₀ α δ β)
    (hd : Jump m R₁ (ranks s.length R₁) t₀ d)
    (f : Lattice.Source r₁ y k v R₁ o σ₁)
    (ha : Lattice.Source.Fund (s := s) f hξ τ p₀.atLayer mask (Zoom.ledger f.scene step mask k d)
      d r₀ c (exp (-(β*R₁))) χ)
    (hc : Disclosure (b ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (ht : Frontier.Price ξ r₀ H z) (hz : 4*((R₁:ℝ)^δ/2) ≤ z)
    (he : exp (-(β*R₁)) ≤ exp (-H))
    (ch : Charge ξ η R₁ (theta R₁) (exp (-(β*R₁))))
    (hg : Grant ξ r₀ (Frontier.Letter.Physical.loss c) χ (exp (-(β*R₁))) (gain R₁ δ)
      ((1/2:ℝ)^L.leaf.card) ((3/2:ℝ)^L.leaf.card) 1 (Scene.dueAt s.length R₁ t₀) 0 n)
    (hn : n+d ≤ k)
    (g : Scene L (w) 0 v R o σ)
    (step' : Choice R (ranks s.length R) k' α' (δ/2) β)
    (hR : R₁ = 8*R) (hk : t₀ = k'+120) (hδ : 0 < δ) (hu : 39304 ≤ (R:ℝ)^(δ/2))
    (hv : 512*Lattice.span R₁ (ranks s.length R₁) t₀ ≤ v)
    (h : Joining.Experiment.Projects (A₀) (A) ((L.embedding k).project b))
    (hclean : Clean ξ η R (exp (-(β*R₁))))
    {q : Reference.Letters B} {P : Recovery.Letter.Sensor B 0 ℓ}
    (hℓ : w = ℓ) (hp : Reported ξ q P κ η) (hf : Extract.Plane r P 0 (cube o v R)) :
    Products k' g b s (A).weight (A).base (δ/2) := by
  subst R₁ ℓ
  have h₁ := spend (L := L) (k := k) (τ := τ) step hd f ha hc hs ht hz he ch hg hn
  exact convey r r₁ τ p₀ hξ f.scene step g step' hk hδ hu hv h
    (terminal (s := s) r τ p₀ hξ g hf hp hclean) h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
