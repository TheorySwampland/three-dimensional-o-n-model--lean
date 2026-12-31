module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Subtree

/-! The prefix lies in the descendant subtrees. A rim of raw
observations is retained on their outer boundary. These two facts
allow the same local experiment in both posterior comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Frontier (Ordered)
open Raw (Draw Evidence)
open Raw.Exchange (splice patch Rows)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R : Finset I}
    {i j : I} {x y z : Draw Λ (∀ i, A i)}

open Raw (Panel Pair)
open Raw.Exchange (Aligned splice Fits Carries block)
open Sweep (State Status)
open March (mark Active Zone Closed)
open Shield.Tree (Balls)

variable {T E : Type}  [MetricSpace E] {B : Board Λ A}
    {G : Balls T E} {Z : Zone G} {s : State T} {P : Panel T (∀ i, A i)}
    {D F : Evidence (∀ i, A i)} {a b u v : Draw Λ (∀ i, A i)}
    {J : T → Draw Λ (∀ i, A i) → ℝ}


open Raw.Exchange (Within Access Free Box beyond)
open Raw (Probe earlier priorState)
open StatisticalMechanics

variable {N : Station B P} {H : Evidence (∀ i, A i)} {t : T} {L : Frontier.Layout T}

open MeasureTheory NonGaussian
open Raw.Exchange (Correct)
variable [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {K : Ordered I A (Pattern 2 Λ)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {d : Bias B} {w : Raw.Weight Λ (∀ i, A i)} {V : Probe Λ (∀ i, A i)}

structure Parcel (N : Station B P) (S : Finset Site) (R : Finset I) (t : T)
    (V : Probe Λ (∀ i, A i)) : Prop where
  inside : neighborhood S ⊆ Λ
  cover : ∀ i ∈ neighborhood S, i ∉ S → i ∈ V.rim.pins
  rim : V.rim.Adds (beyond (Λ := Λ) S R)
  tree : Subtree B S R V.known
  center : N.source t ∈ R
  small : Within (Λ := Λ) V.known S R
  read : V.read = (V.known.join (P.one t)).reading

namespace Parcel

variable (h : Parcel N S R t V)

include h in
omit [∀ i, Nonempty (A i)] in
theorem cross (he : V.wall.same x y) : B.Cross S R x y :=
  h.tree.cross ((V.known.left V.rim).same he)

include h in
omit [∀ i, Nonempty (A i)] in
theorem box (hk : B.Feeds K) : Box V S R K where
  inside := h.inside
  collar i hi hj := mem_union_right _ (h.cover i hi hj)
  fixed u v he := Evidence.same_join.mpr
    ⟨((V.known.left V.rim).same he).trans (h.small u v),
      ((Raw.Exchange.clear S R).of_adds h.rim).keep he⟩
  rows _ _ he := (h.cross he).rows hk

include h in
theorem joint (hν : IsFreeBoundaryState betaChi ν) (hk : B.Feeds K)
    (hw : Carries w ν K d.weight) (hv : Carries V.ref ν K d.weight)
    (ho : ∀ x y, d.external (splice S R x y) = d.external x) :
    Correct V (P.one t) w S R :=
  (h.box hk).correct hν hw hv (fun x y he => d.pair (h.cross he) (ho x y) (ho y x))
    h.small (h.tree.within N h.center) h.read

include h in
theorem single (hν : IsFreeBoundaryState betaChi ν) (hk : B.Feeds K)
    (hw : Carries w ν K d.weight) (hv : Carries V.ref ν K (fun _ => 1))
    (ho : ∀ x y, d.external (splice S R x y) = d.external x)
    (hd : Disjoint d.terms R) :
    Correct V (P.one t) w S R :=
  (h.box hk).correct hν hw hv
    (fun x y he => congrArg (· * 1) (d.single (h.cross he) (ho x y) hd))
    h.small (h.tree.within N h.center) h.read

end Parcel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
