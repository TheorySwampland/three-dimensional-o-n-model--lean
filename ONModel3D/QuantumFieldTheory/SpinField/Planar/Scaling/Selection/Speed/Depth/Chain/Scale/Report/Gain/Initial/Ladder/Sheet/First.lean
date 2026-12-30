module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Toggle

/-! Optional fixed rows and a choice of two fixed experiments.
Their private variables can be sampled in advance, before the heights
of the second experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory
open Recovery.Letter.White (signal)
open scoped Classical

variable {I J E U : Type} [MeasurableSpace E] [MeasurableSpace U]
    {q L : ℕ} {d K m : ℝ} {c : Site} (A : First E I q d K m c L) (S : Set Site)

def First.mask : First E I q d K m c L where
  cell i := if i ∈ S then A.cell i else fun _ => ∅
  label := A.label
  weight := A.weight
  inside i := by
    by_cases hi : i ∈ S
    · simpa only [hi,ite_true] using A.inside i
    simp only [hi,ite_false,Finset.empty_subset,implies_true]
  apart i := by
    by_cases hi : i ∈ S
    · simpa only [hi,ite_true] using A.apart i
    simp [hi,Pairwise]
  small i := by
    by_cases hi : i ∈ S
    · simpa only [hi,ite_true] using A.small i
    simp [hi]
  positive := A.positive
  bound := A.bound
  measurable := A.measurable

theorem First.mask_rows (X : ℝ) : (A.mask S).rows X = Draw.muted S (A.rows X) := by
  funext i σ e k
  by_cases hi : i ∈ S <;> simp [First.rows,First.mask,Draw.muted,hi,signal]

variable (B : First U J q d K m c L)

def First.choice : First (E × U) (I ⊕ J) q d K m c L where
  cell := toggle S A.cell B.cell
  label i := Sum.elim (A.label i) (B.label i)
  weight i e := Sum.elim (A.weight i e.1) (B.weight i e.2)
  inside := by
    rintro i (j | j) x hx
    · exact A.inside i j (left_mem hx).2
    · exact B.inside i j (right_mem hx).2
  apart i := toggle_apart (A.apart i) (B.apart i)
  small i := toggle_small (A.small i) (B.small i)
  positive := by
    rintro i e (j | j)
    · exact A.positive i _ j
    · exact B.positive i _ j
  bound := by
    rintro i e (j | j)
    · exact A.bound i _ j
    · exact B.bound i _ j
  measurable := by
    rintro i (j | j)
    · exact (A.measurable i j).comp measurable_fst
    · exact (B.measurable i j).comp measurable_snd

theorem First.choice_rows (X : ℝ) : (A.choice S B).rows X =
    Draw.together (Draw.muted S (A.rows X)) (Draw.muted Sᶜ (B.rows X)) :=
  toggle_signal (g := fun i e j => Real.sqrt (A.weight i e j / X))
    (h := fun i e j => Real.sqrt (B.weight i e j / X)) S A.cell B.cell
    (fun i e j => Real.sqrt ((A.choice S B).weight i e j / X))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
