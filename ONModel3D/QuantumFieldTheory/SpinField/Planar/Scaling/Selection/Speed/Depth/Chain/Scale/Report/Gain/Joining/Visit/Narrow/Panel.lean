module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Derive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Ordinary

/-! Ordinary-word input to a measured graph comparison. The order
threshold in the moving estimate is chosen uniformly over the retained
graphs and over all ready words, including the words under each inverse. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Meet Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Request (F : Flow.Frame κ) (ε : ℝ) (a : ℕ → ℝ) (B D : ℕ) where
  label : Label F.size a B
  word : Words label.tone
  ready : Ready ε label.tone (depth a D label.time) word

variable {ε : ℝ} {a : ℕ → ℝ} {B D : ℕ}

def Request.time (i : Request F ε a B D) := i.label.time

abbrev Supply (F : Flow.Frame κ) (a : ℕ → ℝ) (B : ℕ) :=
  ∀ q : Label F.size a B, Words q.tone → Graph.Slot

def Request.value (U : Supply F a B) (i : Request F ε a B D) := U i.label i.word

variable [Fintype κ] [DecidableEq κ]

def WordReports (l : Filter ℕ) (y : ℕ → X) (a : ℕ → ℝ) (F : Flow.Frame κ)
    (b : Book κ) (β ε : ℝ) (p : ℕ → ℕ → List Signal.Mark → X → WordJet.Direction)
    (Z : ℕ → Table.Map F.Tone) : Prop :=
  ∀ B, ∃ K H c : ℝ, 1 ≤ K ∧ 0 ≤ H ∧ 0 < c ∧ ∀ᶠ D in atTop,
    ∃ U : Supply F a B,
      (∀ᶠ q : Label F.size a B in comap Label.time l,
        ∃ r : Realization b q.tone, Z q.time q.tone = (Layer.load F β q.tone)⁻¹ * r.value ∧
        ∀ w, Ready ε q.tone (depth a D q.time) w →
          (U q w).series = probe b p q.time (depth a D q.time) q.tone (y q.time) w ∧
          (U q w).actual = r.point w ∧ 1 ≤ (U q w).cost ∧ Graph.Charge (U q w) K (w.card+1)) ∧
      let L := comap (Request.time (F := F) (ε := ε) (a := a) (B := B) (D := D)) l
      Graph.Growth L (a ∘ Request.time) (Request.value U) ∧
      Graph.Transfer L (a ∘ Request.time) (Request.value U) H c D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
