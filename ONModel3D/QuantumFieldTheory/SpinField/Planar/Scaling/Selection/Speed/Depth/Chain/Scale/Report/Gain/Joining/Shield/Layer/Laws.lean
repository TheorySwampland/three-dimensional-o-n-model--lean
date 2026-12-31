module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Factors

/-! For a later task the private weight is unchanged or is wholly
outside the exchanged box. This covers both the original survey
and an investigation inside an untilted box. -/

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
open Raw.Exchange (Correct Access Within Free beyond)
open March (Zone Spacing Next)
open Shield.Tree (Balls)

namespace Spot

variable (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)

open MeasureTheory NonGaussian
open Raw.Exchange (splice Carries)
open Frontier (Ordered)
open scoped ENNReal

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}
    {d : Bias (board σ b)}
    {μ ν : Weight L.region (L.State B U)}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {w : T → Weight L.region (L.State B U)}
    {D : Frontier.Layout T}

structure Local (σ : Sensor L) (b : U → B) (q : Spot L s.length)
    (ξ : ProbabilityMeasure (SpinConfiguration 2))
    (K : Ordered L.Index (L.letter B U) (Pattern 2 L.region))
    (μ ν : Weight L.region (L.State B U)) where
  first : Bias (board σ b)
  second : Bias (board σ b)
  left : Carries μ ξ K first.weight
  right : Carries ν ξ K second.weight
  balance : ∀ u v, (board σ b).Cross q.raw q.tree u v →
    first.weight (splice q.raw q.tree u v)*second.weight (splice q.raw q.tree v u) =
      first.weight u*second.weight v

variable {σ b q}

def pair (h : Carries μ ξ K d.weight) (q : Spot L s.length)
    (he : ∀ u v, d.external (splice q.raw q.tree u v) = d.external u) :
    Local σ b q ξ K μ μ :=
  ⟨d,d,h,h,fun u v hc => d.pair hc (he u v) (he v u)⟩

def single (h : Carries μ ξ K d.weight) (g : Carries ν ξ K (fun _ => 1))
    (q : Spot L s.length) (he : ∀ u v, d.external (splice q.raw q.tree u v) = d.external u)
    (hd : Disjoint d.terms q.tree) :
    Local σ b q ξ K μ ν where
  first := d
  second := .plain _
  left := h
  right x := by rw [Bias.plain_weight]; exact g x
  balance u v hc := by rw [Bias.plain_weight,Bias.plain_weight,d.single hc (he u v) hd]

theorem correct (hξ : IsFreeBoundaryState betaChi ξ) (hk : (board σ b).Feeds K)
    (h : (q t).Fits σ) (e : Local σ b (q t) ξ K μ (w t)) :
    Correct (probes σ b s q w t) ((panel σ b s q).one t) μ (q t).raw (q t).tree := by
  have p := parcel q σ b w h
  exact (p.box hk).correct hξ e.left e.right
    (fun u v he => e.balance u v (p.cross he)) p.small
    (p.tree.within (station σ b s q) p.center) p.read

variable [MeasurableSpace.CountableOrCountablyGenerated
    (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]
    [IsProbabilityMeasure μ.law] {C : T → Finset (Finset T)} {θ : ℝ}

theorem boundary (hξ : IsFreeBoundaryState betaChi ξ) (hk : (board σ b).Feeds K)
    (h : ∀ i, (q i).Fits σ) (e : Local σ b (q t) ξ K μ (w t))
    (ha : ∀ j, D.apart t j → Apart (q j) (q t))
    (hi : ∀ S ∈ C t, ∀ j ∈ S, neighborhood (q j).raw ⊆ (q t).raw ∧
      (q j).tree ⊆ (q t).tree) :
    Frontier.Boundary (Raw.survey (probes σ b s q w) θ C) D μ.law t
      (((beyond (Λ := L.region) (q t).raw (q t).tree).join
        (probes σ b s q w t).wall).outside L.region)
      ((w t).posterior (probes σ b s q w t).wall) := by
  have p := parcel q σ b w (h t)
  exact (p.box hk).boundary hξ e.left e.right (fun u v he => e.balance u v (p.cross he))
    (total_within ((q t).fixed σ b (w t) (h t)))
    (fun S hS j hj => total_within (((q j).wall σ b (w j) (h j)).trans
      (total_mono (hi S hS j hj).1 (hi S hS j hj).2)))
    (fun j hj => ((q j).wall σ b (w j) (h j)).trans (away q σ b (ha _ hj)))
    (fun j hj => ((q j).fixed σ b (w j) (h j)).trans
      ((total_mono (subset_neighborhood _) (Subset.refl _)).trans (away q σ b (ha _ hj))))

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
