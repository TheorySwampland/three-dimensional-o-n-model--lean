module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Previous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Inside

/-! A union of complete descendant subtrees admits a replacement
conditional on its root letters. Only tasks rooted inside these
subtrees can have required a local prefix. -/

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

structure Subtree (B : Board Λ A) (S : Finset Site) (R : Finset I)
    (H : Evidence (∀ i, A i)) : Prop where
  child : ∀ i j, B.child i j → i ∈ R → j ∈ R
  raw : ∀ i j, B.raw i j → (i ∈ R ↔ j.val ∈ S)
  top : ∀ i j, B.child i j → i ∉ R → j ∈ R →
    ∀ u v, H.same u v → B.label j u v

namespace Subtree

variable (h : Subtree B S R H)

include h in
theorem cross (he : H.same u v) : B.Cross S R u v := by
  constructor
  · intro i j hj hu
    have hn : i ∉ R := fun hi => hu (iff_of_true hi (h.child i j hj hi))
    have hm : j ∈ R := by
      by_contra hh
      exact hu (iff_of_false hn hh)
    exact h.top i j hj hn hm _ _ he
  exact fun i j hj hu => (hu (h.raw i j hj)).elim

include h in
theorem within (N : Station B P) (ht : N.source t ∈ R) :
    Within (Λ := Λ) (P.one t) S R := by
  intro u v
  apply N.single
  refine ⟨⟨?_,?_⟩,(ite_eq_left ht).symm⟩
  · intro j hj
    simpa only [Board.label,splice,patch,ite_eq_left (h.child _ _ hj ht)] using
      Board.label.refl B j v
  intro j hj
  rw [Raw.Exchange.spin,ite_eq_left ((h.raw _ _ hj).mp ht)]

include h in
theorem previous (N : Station B P)
    (hp : ∀ i : ↥Λ, i.val ∈ (P.one t).pins → B.raw (N.source t) i)
    (he : N.source t ∈ R → (P.one t).Adds H) :
    Access (Λ := Λ) (P.one t) H S R := by
  constructor
  · intro i hi hj
    exact (he ((h.raw _ _ (hp i hj)).mpr hi)).1 hj
  intro u v hu
  by_cases ht : N.source t ∈ R
  · exact (((he ht).same hu).trans (h.within N ht u v)).2
  exact (N.single _ _ _ ((h.cross hu).old ht)).2

include h in
theorem free (N : Station B P)
    (hp : ∀ j, ∀ i : ↥Λ, i.val ∈ (P.one j).pins → B.raw (N.source j) i)
    (he : ∀ j, earlier Z L t j → N.source j ∈ R → (P.one j).Adds H)
    (ho : ∀ j, Z.use j → L.apart t j → N.source j ∉ R)
    (ha : ∀ j, Z.use j → L.apart t j → (P.all j).Adds (beyond (Λ := Λ) S R)) :
    Free (Λ := Λ) P H Z L t S R := by
  exact ⟨fun j hj => h.previous N (hp j) (he j hj),
    fun j hu hj => ⟨h.previous N (hp j) (fun hn => (ho _ hu hj hn).elim),
      (Raw.Exchange.clear S R).of_adds (ha j hu hj)⟩⟩

end Subtree

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
