module

public import ONModel3D.Definition

/-! The marked encounter count of large-charge/jointgate.md. At each
marked site one pair of visits has been selected, so the two orders
refer to the same visit choices in every subcube. The four outer labels
are retained for the avoidance condition in large-charge/encounter.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open scoped Classical

/-- Half-open cube of side r and lower corner o. -/
def cube (o : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun i => Finset.Ico (o i) (o i + r)

/-- Endpoint exclusion radius for a subdivision of mesh l. -/
def radius (l : ℕ) : ℕ := max 1 (l / 3)

def nearCount (A : Finset Site) (l : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun p => dist p.1 p.2 < (l : ℝ)).card

/-- Two orders of the selected pairs along the same two open trails. -/
def Ordered (first second : Site → ℕ) {m : ℕ} (t : Fin m → Site) : Prop :=
  StrictMono (first ∘ t) ∧ (StrictMono (second ∘ t) ∨ StrictAnti (second ∘ t))

/-- The distinctness requirement concerns marked sites and the four
outer legs. The outer legs themselves are allowed to coincide. -/
def Good (first second : Site → ℕ) (endpt : Fin 4 → Site) (l : ℕ) {m : ℕ}
    (t : Fin m → Site) : Prop :=
  Pairwise (fun i j => (l : ℝ) ≤ dist (t i) (t j)) ∧
    (∀ i j, (radius l : ℝ) ≤ dist (t i) (endpt j)) ∧ Ordered first second t

def tupleCount (A : Finset Site) (first second : Site → ℕ) (endpt : Fin 4 → Site)
    (m l : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin m => A).filter (Good first second endpt l)).card

/-- One marked sample, restricted to the same-sign connection event.
The underlying measure of this event need not be normalized. -/
structure Sample where
  marks : Finset Site
  first : Site → ℕ
  second : Site → ℕ
  endpt : Fin 4 → Site
  inj₁ : Set.InjOn first ↑marks
  inj₂ : Set.InjOn second ↑marks

/-- Number of marked encounters in a test region. -/
def count (D : Finset Site) (s : Sample) : ℝ := ((s.marks ∩ D).card : ℝ)

/-- All marked m-tuples satisfying both order and exclusion constraints. -/
def tuples (D : Finset Site) (m l : ℕ) (s : Sample) : ℝ :=
  tupleCount (s.marks ∩ D) s.first s.second s.endpt m l

/-- A fixed site's marked visit. -/
def visit (x : Site) (s : Sample) : ℝ := if x ∈ s.marks then 1 else 0

/-- A prescribed ordered tuple of marked visits. -/
def chain {m : ℕ} (l : ℕ) (t : Fin m → Site) (s : Sample) : ℝ :=
  if (∀ i, t i ∈ s.marks) ∧ Good s.first s.second s.endpt l t then 1 else 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end
