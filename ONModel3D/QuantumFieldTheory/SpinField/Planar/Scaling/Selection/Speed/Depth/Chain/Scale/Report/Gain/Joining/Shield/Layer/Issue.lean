module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Index

/-! Each parent has an initial letter and a finite number of
graded disclosures. A sensor instead has one angle disclosure.
The set of tasks in an exploration can restrict this collection. -/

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


open Sensor (board parent pins children label pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}

abbrev Issue (L : Layout m) (n : ℕ) := Pixel L ⊕ (↥L.nodes × Option (Fin n))

namespace Issue

variable {n : ℕ}

def source : Issue L n → L.Index
  | .inl p => .inl p
  | .inr (z,_) => .inr z

def one (σ : Sensor L) (b : U → B) (s : List (Stage (Word B m × U))) :
    Issue L s.length → Evidence (L.State B U)
  | .inl p => angles _ (σ p)
  | .inr (z,none) => .record fun w => extract b w (.inr z)
  | .inr (z,some a) => .record (grade s a ∘ parent b z)

theorem one_pins (σ : Sensor L) (b : U → B) (s : List (Stage (Word B m × U)))
    (j : Issue L s.length) :
    (one σ b s j).pins = pins σ (source j) := by
  rcases j with p|⟨z,_|a⟩ <;> rfl

theorem agree {j : Issue L s.length} (h : (board σ b).Cell (source j) x y) :
    (one σ b s j).same x y := by
  rcases j with p|⟨z,_|a⟩
  · exact angles_same.mpr (pixel.mp h).1
  · exact ⟨fun _ he => (notMem_empty _ he).elim,(label.mp h.label_eq).symm⟩
  exact ⟨fun _ he => (notMem_empty _ he).elim,congrArg (grade s a) (Sensor.cell.mp h).symm⟩

theorem recover (h : Disclosure (b ∘ Prod.snd) s)
    (hc : ∀ a, (one σ b s (.inr (z,a))).same x y) :
    (board σ b).Cell (.inr z) x y := by
  apply Sensor.cell.mpr
  exact h.recover (Eq.symm (hc none).2) (fun a => Eq.symm (hc (some a)).2)

theorem support {j : Issue L s.length} {S : Finset Site} {R : Finset L.Index}
    (hr : source j ∈ R) (hd : children L (source j) ⊆ R)
    (hs : pins σ (source j) ⊆ S) :
    (one σ b s j).Adds (total (L.letter B U) S R) := by
  refine ⟨by rwa [one_pins],?_⟩
  intro u v he
  rcases j with p|⟨z,_|a⟩
  · rfl
  · exact (common (he _ hr)).symm
  apply congrArg (grade s a)
  exact Prod.ext (funext fun d => (common (he _ (hd (mem_image.mpr
    ⟨d,mem_univ _,rfl⟩)))).symm) (he _ hr).symm

def panel (σ : Sensor L) (b : U → B) (s : List (Stage (Word B m × U)))
    (f : T → Issue L s.length) (H : T → Finset Site) (R : T → Finset L.Index) :
    Raw.Panel T (L.State B U) :=
  ⟨one σ b s ∘ f,fun i => total _ (H i) (R i)⟩

def station (σ : Sensor L) (b : U → B) (s : List (Stage (Word B m × U)))
    (f : T → Issue L s.length) (H : T → Finset Site) (R : T → Finset L.Index) :
    Station (board σ b) (panel σ b s f H R) :=
  ⟨source ∘ f,fun _ _ _ h => agree h⟩

end Issue

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
