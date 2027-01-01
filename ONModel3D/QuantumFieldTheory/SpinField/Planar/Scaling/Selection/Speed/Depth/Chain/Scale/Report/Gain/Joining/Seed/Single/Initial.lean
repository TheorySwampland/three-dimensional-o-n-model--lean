module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Visit

/-! Put already known angles first in the palette. At every other
position the supplemented prefix is the ordinary bottom prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Issue (source)
open Raw (Draw Weight Evidence)
open Layer.Sensor (board pins)
open Spot (panel station)
open Recovery.Letter (Word)
open Frontier.Letter.Physical (extract)
open March (Zone Legal Inside Closed)

variable {m n ℓ v R d : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {B U : Type} {b : U → B} {s : List (History.Stage (Word B m × U))}
    {mask : Issue L s.length → Prop}
    {D : Frontier.Layout (Query L s.length ℓ 0 v R o)}
    {Z : Zone (g.mesh mask).balls}
    {F J : Evidence (L.State B U)} {l r : ℝ}
    {u : Query L s.length ℓ 0 v R o}
    {h : Sweep.State (Query L s.length ℓ 0 v R o)}
    {i : L.Index}

def initial (σ : Layer.Sensor L) (J : Evidence (L.State B U)) (j : Issue L n) :=
  Stored σ J (source j)

theorem earlier {i j : Issue L n} (hi : Stored σ J (source i)) (hj : ¬ Stored σ J (source j))
    (ha : L.level (source i) = 0) (hb : L.level (source j) = 0) :
    rankOf R (initial σ J) i < rankOf R (initial σ J) j := by
  apply Lattice.order
  rcases i with p|⟨z,a⟩
  · rcases j with q|⟨z,a⟩
    · rw [priority,priority,initial,initial,ite_eq_left hi,ite_eq_right hj,serial,serial]
      decide
    exact (Nat.succ_ne_zero _ hb).elim
  exact (Nat.succ_ne_zero _ ha).elim

private theorem unchanged (q : Spot L n)
    (he : ∀ j, source j ∈ q.mothers → Stored σ J (source j) → j ∈ q.past) :
    addPins σ J q = q := by
  have hh : q.past ∪ univ.filter (fun j : Issue L n =>
      source j ∈ q.mothers ∧ Stored σ J (source j)) = q.past := by
    refine union_eq_left.mpr fun j hj => ?_
    exact he _ (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
  unfold addPins
  simp only [hh]

theorem unknown (g : Scene L ℓ 0 v R o σ)
    (hu : ¬ Stored σ J (source u.val)) :
    spots g J (initial σ J) u = g.dossier 1 (initial σ J) u := by
  refine unchanged _ (fun j hj hs => ?_)
  exact mem_filter.mpr ⟨mem_univ _,hj,earlier hs hu (bottom (u := u) hj)
    (Nat.eq_zero_of_le_zero u.property.1)⟩

theorem known (g : Scene L ℓ 0 v R o σ)
    (hu : Stored σ J (source u.val)) :
    u.val ∈ (spots g J (initial σ J) u).past :=
  (stored ..).mpr (.inr ⟨group_self ..,hu⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
