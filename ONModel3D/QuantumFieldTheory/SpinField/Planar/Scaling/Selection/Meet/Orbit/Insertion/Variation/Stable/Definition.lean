module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Translate

/-! A row comparison uses the same insertion site on its two sides.
The site may change arbitrarily between comparisons. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

structure Stable (f : ℕ → Site → regular hk) : Prop where
  bound : ∀ x : ℕ → Site, Moderate (fun n => f n (x n))
  changes : ∀ x : ℕ → Site, Close (fun n => f (n+1) (x n)) (fun n => f n (x n))

theorem Stable.next {f : ℕ → Site → regular hk} (hf : Stable f) (x : ℕ → Site) :
    Moderate (fun n => f (n+1) (x n)) :=
  (hf.changes x).moderate (hf.bound x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
