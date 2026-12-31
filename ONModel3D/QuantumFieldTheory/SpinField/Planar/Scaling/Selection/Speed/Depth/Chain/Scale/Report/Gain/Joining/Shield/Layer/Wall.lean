module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Run

/-! At a closed cut the two posteriors have identical pinned
coordinates inside. All large disclosures lie outside. The raw pins
on the exterior collar are already matched singles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset StatisticalMechanics
open Frontier (Ordered)
open Raw (Draw Evidence)
open Raw.Exchange (splice patch Rows)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R : Finset I}
    {i j : I} {x y z : Draw Λ (∀ i, A i)}

open Raw (Panel Pair)
open Sweep (State)
open March (mark Active Zone Closed)
open Shield.Tree (Balls)

variable {T E : Type} [Fintype T] [MetricSpace E] {B : Board Λ A}
    {G : Balls T E} {Z : Zone G} {s : State T} {P : Panel T (∀ i, A i)}
    {D F : Evidence (∀ i, A i)} {a b u v : Draw Λ (∀ i, A i)}
    {J : T → Draw Λ (∀ i, A i) → ℝ}

structure Wall (P : Panel T (∀ i, A i)) (Z : Zone G) (s : State T) (S : Finset Site)
    (Λ : Finset Site) : Prop where
  inside : neighborhood S ⊆ Λ
  collar : ∀ z ∈ neighborhood S, z ∉ S → ∃ j, Active Z s j ∧ z ∈ (P.one j).pins
  away : ∀ j, mark s j → Disjoint S (P.item j (s j)).pins

structure Shared (P : Panel T (∀ i, A i)) (s : State T)
    (x y : Draw Λ (∀ i, A i)) : Prop where
  one : ∀ j, s j = .agree → (P.one j).same x y

theorem shared (hp : Pair P J D F a b s x y)
    (hx : (P.stage D s).same x u) (hy : (P.stage F s).same y v) :
    Shared P s u v := by
  constructor
  intro j hj
  have he := (P.records D s j).same hx
  have hf := (P.records F s j).same hy
  rw [hj] at he hf
  exact he.symm.trans ((hp.common j hj).trans hf)

namespace Wall

variable (h : Wall P Z s S Λ)

include h in
theorem collar_matched (hc : Closed Z s) (hp : Pair P J D F a b s x y) :
    Raw.Exchange.Collar (P.stage D s) (P.stage F s) x y S := by
  refine ⟨h.inside,fun z hz ho => ?_⟩
  obtain ⟨j,hj,he⟩ := h.collar z hz ho
  have hs := hj.agree hc
  have hu : z.val ∈ (P.item j (s j)).pins := by rw [hs]; exact he
  exact ⟨(P.records D s j).1 hu,(P.records F s j).1 hu,(hp.common j hs).1 z he⟩

include h in
theorem aligned (hp : Pair P J D F a b s x y)
    (he : Raw.Exchange.Aligned D F x y S) :
    Raw.Exchange.Aligned (P.stage D s) (P.stage F s) x y S := by
  constructor
  · intro z hz
    simp only [Panel.stage,Panel.merge,mem_union,he.pins z hz]
  intro z hz hd
  rcases mem_union.mp hd with hd|hd
  · exact he.fixed z hz hd
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hd
  have hm : ¬ mark s j := fun hm => disjoint_left.mp (h.away j hm) hz hj
  have ha : s j = .agree := by
    change z.val ∈ (P.item j (s j)).pins at hj
    cases e : s j <;> simp [e,mark,Sweep.exposed,Panel.item,Raw.Evidence.empty,
      Raw.Evidence.record] at hm hj ⊢
  apply (hp.common j ha).1 z
  change z.val ∈ (P.item j (s j)).pins at hj
  rw [ha] at hj
  exact hj

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
