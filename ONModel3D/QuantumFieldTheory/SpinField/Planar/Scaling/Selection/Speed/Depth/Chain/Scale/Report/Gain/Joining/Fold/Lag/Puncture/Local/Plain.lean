module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record

/-! For a bounded number of legs the ordinary measured word can be compared to the product of the original normalized insertions, with no shell data left in its domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Filter Finset Reference PowerSeries WordJet Network
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical

variable {κ A X : Type} [Fintype κ] [DecidableEq κ] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {a : ℕ}

def original (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (p : Signal.Mark) (z : A) : Direction :=
  Exchange.Lift.read mark (Relay.Positive.divisor mark U s (-(j:ℤ)) x p.2.1) p.2.2 z

def source (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (p : List Signal.Mark) {S : Finset Site}
    (h : ∀ i : Survey.Index p, (p.get i).1 ∈ S) (z : ↥S → A) :=
  ∏ i : Survey.Index p, original mark U s j x (p.get i) (z ⟨(p.get i).1,h i⟩)

theorem source_read (mark : Fin 2 → A → ℝ) {U : ℤ → Expansion ℕ A X}
    {s j : ℕ} (hc : TreeJet.Consistent U s (-(j:ℤ))) (x : X) (p : List Signal.Mark)
    {S V : Finset Site} (h : ∀ i : Survey.Index p, (p.get i).1 ∈ S)
    (h' : ∀ i : Survey.Index p, (p.get i).1 ∈ V) :
    read U s j x (source mark U s j x p h) = read U s j x (source mark U s j x p h') := by
  rw [Density.read_project U s j hc (show S ⊆ S ∪ V from subset_union_left),
    Density.read_project U s j hc (show V ⊆ S ∪ V from subset_union_right)]
  rfl

def Plain (l : Filter ℕ) (N : ℕ → ℕ) (U : ℤ → Expansion ℕ A X)
    (K : Channel a A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (F : Flow.Frame κ) (b : Book κ) (P : ℕ → ℝ) (α C : ℝ) : Prop :=
  ∀ k M L : ℕ, ∃ d : ℕ, ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ P s →
    ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ u, Magnetic.Word.Geometry.Ready α t j u →
    let p := Contact.marks b t j u
    p.length ≤ L → ∀ S : Finset Site, ∀ h : ∀ i : Survey.Index p, (p.get i).1 ∈ S,
      testNorm k 1 ((Survey.panel K (Y j) mark p).series (Profile.test U s (-(j:ℤ))) x -
        read U s j x (source mark U s j x p h)) ≤ exp (-(M:ℝ)*j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
