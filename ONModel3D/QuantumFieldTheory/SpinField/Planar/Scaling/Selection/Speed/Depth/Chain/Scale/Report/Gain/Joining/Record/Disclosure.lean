module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Pull

/-! The record list is stored in reverse disclosure order. Each
stage sees the output and exactly the readings already disclosed.
At the last stage the full joint letter is determined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}

def Known (b : X → A) (l : List (Stage X)) (x y : X) : Prop :=
  b x = b y ∧ ∀ s ∈ l, s.read x y

def Ordered (b : X → A) : List (Stage X) → Prop
  | [] => True
  | s :: l => (∀ x y, s.before x y ↔ Known b l x y) ∧ Ordered b l

structure Disclosure (b : X → A) (l : List (Stage X)) : Prop where
  order : Ordered b l
  full : ∀ x y, Known b l x y → x = y

theorem known_pull (b : X → A) (l : List (Stage X)) (f : Y → X) (x y : Y) :
    Known (b ∘ f) (l.map (fun s => s.pull f)) x y ↔ Known b l (f x) (f y) := by
  simp only [Known,Function.comp_apply,List.forall_mem_map,Stage.pull]

theorem ordered_pull (b : X → A) (l : List (Stage X)) (f : Y → X)
    (h : Ordered b l) : Ordered (b ∘ f) (l.map (fun s => s.pull f)) := by
  induction l with
  | nil => trivial
  | cons s l ih =>
    rw [Ordered] at h
    rw [List.map_cons,Ordered]
    exact ⟨fun x y => (h.1 (f x) (f y)).trans (known_pull b l f x y).symm,ih h.2⟩

theorem last (F U : Type) :
    Disclosure (Prod.snd : F × U → U) [first F U] := by
  refine ⟨?_,fun x y h => Prod.ext (h.2 _ (List.mem_singleton_self _)) h.1⟩
  simp [Ordered,first,Known]

theorem Disclosure.prior {b : X → A} {l : List (Stage X)} (h : Disclosure b l)
    (F : Type) :
    Disclosure (b ∘ Prod.snd : F × X → A) (first F X :: l.map (fun s => s.pull Prod.snd)) := by
  refine ⟨?_,?_⟩
  · rw [Ordered]
    refine ⟨fun x y => ?_,ordered_pull _ _ _ h.order⟩
    rw [known_pull]
    exact ⟨fun e => by change x.2 = y.2 at e; rw [e]; exact ⟨rfl,fun s _ => s.now.refl _⟩,
      h.full _ _⟩
  intro x y he
  refine Prod.ext (he.2 _ List.mem_cons_self) (h.full _ _ ⟨he.1,?_⟩)
  exact fun s hs => he.2 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hs))

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
