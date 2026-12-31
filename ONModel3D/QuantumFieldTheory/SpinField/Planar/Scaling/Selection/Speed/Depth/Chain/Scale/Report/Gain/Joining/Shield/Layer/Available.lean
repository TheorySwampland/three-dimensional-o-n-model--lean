module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Panel

/-! Recover a local prefix either directly from the shorter
initial record or from disclosures already completed by the march.
A complete family of grades supplies every daughter letter. -/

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
open Raw (earlier priorState)
variable {E : Type} [MetricSpace E] {G : Balls T E} {Z : Zone G} {D : Frontier.Layout T}
    {F : Evidence (L.State B U)} {q σ b}

def available (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)
    (Z : Zone G) (D : Frontier.Layout T) (t : T) (F : Evidence (L.State B U))
    (j : Issue L s.length) :=
  (one σ b s j).Adds F ∨ ∃ i, earlier Z D t i ∧ (q i).home = j

def supplied (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)
    (Z : Zone G) (D : Frontier.Layout T) (t : T) (F : Evidence (L.State B U))
    (j : L.Index) :=
  (∀ u v, F.code u v → extract b u j = extract b v j) ∨
    ∃ z : ↥L.nodes, j ∈ children L (.inr z) ∧
      ∀ a, available q σ b Z D t F (.inr (z,a))

variable [Fintype T]

theorem available.adds {j : Issue L s.length} (h : available q σ b Z D t F j) :
    (one σ b s j).Adds ((panel σ b s q).stage F (priorState Z D t)) := by
  rcases h with h|⟨i,hi,rfl⟩
  · exact h.trans ((panel σ b s q).prior _ _)
  have he := (panel σ b s q).records F (priorState Z D t) i
  rw [show priorState Z D t i = .agree from ite_eq_left hi] at he
  exact he

theorem supplied.equal (hc : Disclosure (b ∘ Prod.snd) s) {j : L.Index}
    (h : supplied q σ b Z D t F j) (u v : L.State B U)
    (he : ((panel σ b s q).stage F (priorState Z D t)).code u v) :
    extract b u j = extract b v j := by
  rcases h with h|⟨z,hj,h⟩
  · exact h _ _ he.1
  let η : Pattern 2 L.region := fun j => Stress.Fixed.exterior 0 j.val
  have ht : ((panel σ b s q).stage F (priorState Z D t)).same (η,u) (η,v) :=
    ⟨fun _ _ => rfl,he⟩
  have hcell := Issue.recover hc (fun a => (h a).adds.same ht)
  exact label.mp (hcell.letters j hj)

theorem prefix_adds (hc : Disclosure (b ∘ Prod.snd) s)
    (hh : ∀ j ∈ (q t).mothers, supplied q σ b Z D t F j)
    (hp : ∀ j ∈ (q t).past, available q σ b Z D t F j) :
    ((q t).known σ b s).Adds ((panel σ b s q).stage F (priorState Z D t)) :=
  (q t).prior σ b (fun u v he j hj => (hh j hj).equal hc u v he)
    (fun j hj => (hp j hj).adds)

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
