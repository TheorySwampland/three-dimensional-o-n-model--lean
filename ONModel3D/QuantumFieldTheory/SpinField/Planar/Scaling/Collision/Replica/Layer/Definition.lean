module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Shell.Gauge

/-! A finite collection of vertical fields with separate vacuum
denominators. The signs are constant on each field, not necessarily
the same across different fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open Free (Dose Legs)

variable {K : Type}

def total (f : K → Dose) (s : Finset K) : Dose := ∑ j ∈ s, f j

def vacuum (ν : State) (f : K → Dose) (s : Finset K) : ℝ := ∏ j ∈ s, Free.mass ν (f j)

def read (ν : State) (f : K → Dose) (s : Finset K) (P N : Legs) : ℝ :=
  Free.physical ν (total f s) P N / vacuum ν f s

def advance (ν : State) (f : K → Dose) (s : Finset K) (j : K) (P N : Legs) : ℝ :=
  Free.linear ν (total f s) (f j) P N / vacuum ν f s

def Signed (f : K → Dose) : Prop := ∀ j, 0 ≤ f j ∨ f j ≤ 0

variable [Fintype K]

structure Family (ν : State) (f : K → Dose) (a b : Site → ℝ) (u : K → ℝ)
    (S : Site → Site → Prop) : Prop where
  pos : ∀ j, 0 ≤ f j
  scale : Free.Scale ν (total f Finset.univ) a b
  sep : Free.Separated ν (total f Finset.univ) a b S
  cost : ∀ j, Free.Cost ν (f j) a b (u j)
  disjoint : ∀ j k, j ≠ k → ∀ x, f j x ≠ 0 → f k x = 0
  apart : ∀ j k, j ≠ k → ∀ x y, f j x ≠ 0 → f k y ≠ 0 → S x y

/-- Row bounds inside the active region, before extending the units
to sites without vertical interactions. -/
structure Interior (ν : State) (f : K → Dose) (a b : Site → ℝ) (u : K → ℝ) : Prop where
  pos : ∀ j, 0 ≤ f j
  ha : ∀ i, 0 < a i
  hb : ∀ i, 0 < b i
  nonneg : 0 ≤ u
  total : ∀ j, ∑ i ∈ (f j).support, f j i * a i * b i ≤ u j
  rows : ∀ i, Layer.total f Finset.univ i ≠ 0 → ∀ c ∈ ({a,b} : Set (Site → ℝ)),
    ∑ x ∈ (Layer.total f Finset.univ).support,
      Free.edge ν i x * Layer.total f Finset.univ x * c x ≤ 1/2 * c i
  row : ∀ i, Layer.total f Finset.univ i ≠ 0 → ∀ c ∈ ({a,b} : Set (Site → ℝ)),
    ∀ j, ∑ x ∈ (f j).support, Free.edge ν i x * f j x * c x ≤ u j * c i
  disjoint : ∀ j k, j ≠ k → ∀ x, f j x ≠ 0 → f k x = 0
  apart : ∀ j k, j ≠ k → ∀ x y, f j x ≠ 0 → f k y ≠ 0 → Free.edge ν x y ≤ a x * b y / 4

def growth (U : ℝ) := 1 + 2 * U

def charge (d : ℕ) (U : ℝ) := Real.exp (8*U^2) * price d (3*U) * 9

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
end
