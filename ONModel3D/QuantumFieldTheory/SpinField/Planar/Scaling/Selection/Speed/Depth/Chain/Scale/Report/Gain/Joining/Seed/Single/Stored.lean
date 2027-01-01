module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Request
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Halo

/-! At height zero the earlier queries are supplemented by
all pre-read tiles. Re-querying a disclosed tile adds no new
information and counts no bad event. -/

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

def Stored (σ : Layer.Sensor L) (J : Evidence (L.State B U)) (i : L.Index) :=
  ∃ j ∈ pins σ i, j ∈ J.pins

def addPins (σ : Layer.Sensor L) (J : Evidence (L.State B U)) (q : Spot L n) : Spot L n := { q with
  past := q.past ∪ univ.filter fun j => source j ∈ q.mothers ∧ Stored σ J (source j)
  previous j hj := (mem_union.mp hj).elim (q.previous j) fun h => (mem_filter.mp h).2.1 }

theorem stored (q : Spot L n) (j : Issue L n) :
    j ∈ (addPins σ J q).past ↔ j ∈ q.past ∨ source j ∈ q.mothers ∧ Stored σ J (source j) := by
  simp only [addPins,mem_union,mem_filter,mem_univ,true_and]

theorem fits (g : Scene L ℓ 0 v R o σ) (d : ℕ) (mask : Issue L n → Prop)
    (J : Evidence (L.State B U)) (u : Query L n ℓ 0 v R o) :
    (addPins σ J (g.dossier d mask u)).Fits σ :=
  ⟨(g.fits u (d := d) (mask := mask)).below,(g.fits u (d := d) (mask := mask)).above⟩

structure Visible (g : Scene L ℓ 0 v R o σ) (J F : Evidence (L.State B U)) : Prop where
  adds : F.Adds J
  label : ∀ p : Pixel L, allowed L ℓ 0 v R o (.inl p) →
    ∀ x y, F.code x y → x (.inl p) = y (.inl p)
  pinned : ∀ p : Pixel L, allowed L ℓ 0 v R o (.inl p) →
    Stored σ J (.inl p) → σ p ⊆ F.pins

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
