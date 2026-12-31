module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Portion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Inner

/-! Use the true unweighted array to bound both forms of the
local prediction cost at any canonical private grade. The radius
of the collar can be selected independently of the report box. -/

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
open Lottery (Table family full Factors)

variable [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {N k ℓ : ℕ} {P : Recovery.Letter.Sensor (Word B m) 0 ℓ}
    {a : Stage (Word B m × U)} {δ : ℝ}


open Stress.Fixed.Construction.Mesh.Root.Block (index tile)
open History (atIndex)
variable {s₀ : List (Stage (Word B m × U))} {j₀ : Fin s₀.length}
    {q : Spot L s₀.length} {θ : ↥(box N) → ↥L.nodes}
    {i₀ : ↥(box N)} {t₀ : ℕ}

namespace Spot

open Frontier.Letter.Physical (Inner rimCost)
open Joining.Seed
open Passage.Cover (Canonical)
open Real (exp)

variable {R₀ H : Finset Site} {δ₀ A c θ₀ : ℝ} {w : Weight L.region (L.State B U)}
    {r : Rows L B} {Z₀ : Finset Site}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 L.region × L.State B U) (Pattern 2 L.region × L.State B U)]


def Cheap (v : Probe L.region (L.State B U)) (θ₀ A c : ℝ) (t₀ : ℕ) : Prop :=
  (∫ x, rimCost v x ∂v.ref.law) ≤ 2*(A*(1+(t₀:ℝ))^2*exp (-(c*t₀))) ∧
  (∫ x, v.hit θ₀ x ∂v.ref.law) ≤ 8/θ₀*(A*(1+(t₀:ℝ))^2*exp (-(c*t₀)))

theorem Portion.cost (h : Portion q j₀ θ i₀ t₀)
    (hc : Disclosure (b ∘ Prod.snd) s₀) (σ : Sensor L)
    (τ : Balance.Track B ρ J b G) (p : PricesAt B m Z₀) (k : ℕ)
    (hν : IsFreeBoundaryState betaChi ν) (hs : Canonical B ρ J s₀)
    (hp : Grade.Price ν δ₀ A c) (hd : δ ≤ δ₀) (hv : ρ.Valid P δ)
    (hl : L.Separate) (he : ∀ i j, (θ i).val.1 = (θ j).val.1) (hi : Function.Injective θ)
    (hr : ∀ i, originalAt ρ r (θ i))
    (ha : ∀ σ i, daughterLaw ρ.kernel r (read L.region σ) (θ i) = P.read σ i.val)
    (hw : ∀ j ∈ neighborhood R₀ \ R₀, index 0 ℓ j ∉ H)
    (ht : 16 ≤ t₀) (hT : StatisticalMechanics.move i₀.val (box t₀) ⊆ H)
    (hN : H ⊆ box N) (hh : 0 < θ₀) :
    Cheap (Inner.probe q σ b (r.restart τ p k hν).base R₀) θ₀ A c t₀ := by
  obtain ⟨g⟩ := Link.exists_link hs P hv (atIndex s₀ j₀) (List.get_mem ..)
  let w : Weight L.region (L.State B U) := (r.restart τ p k hν).base
  let V := Inner.probe q σ b w R₀
  have : IsProbabilityMeasure w.law := (r.restart τ p k hν).base_prob
  have hx : Factors (g.project θ b) V V.wall ℓ (q.chosen j₀ θ) H i₀ t₀ :=
    by
      have hz := h.factors (w := w) g hc σ hw
      exact ⟨hz.miss,hz.adds,hz.away,hz.fixed,hz.shown,hz.reading⟩
  let W : Table w ν (g.project θ b) g.source g.nextLaw g.tail := by
    let Rep (i : Fintype (L.State B U)) :=
      letI := i
      Table w ν (g.project θ b) g.source g.nextLaw g.tail
    let j : Fintype (L.State B U) := by
      letI : DecidableEq L.Index := indexDecidable L
      exact inferInstanceAs (Fintype (L.State B U))
    have hv : Rep j := g.actual θ b r τ p k hν hl he hi hr ha
    exact cast (congrArg Rep (Subsingleton.elim j _)) hv
  exact W.price hx hp rfl g.valid hd ht hT hN hh

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
