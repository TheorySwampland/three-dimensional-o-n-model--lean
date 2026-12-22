module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Record
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-! Intervals of dyadic exponents, in the order in which a bridge meets
the selected scales. Unused gaps do not contribute an entry or a cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

/-- The interval (u,v] is traversed from the outer scale v towards u. -/
structure Segment where
  u : ℕ
  v : ℕ
  long : Bool
  deriving DecidableEq

/-- Record and exact length at the outer end. -/
def Segment.Valid (x : ℕ → ℝ) (η : ℝ) (k₀ k : ℕ) (s : Segment) : Prop :=
  if s.long then s.u + k = s.v ∧ IsRecord x (1 + η) s.v
  else s.u + k₀ = s.v ∧ IsRecord x (5/6) s.v

/-- Only a short segment followed by a long one requires clearance. -/
def Segment.Before (J : ℕ) (s t : Segment) : Prop :=
  t.v ≤ s.u ∧ (s.long = false → t.long = true → t.v + J ≤ s.u)

/-- The list is in outer-to-inner order, with all gaps allowed. -/
structure Admissible (x : ℕ → ℝ) (η : ℝ) (k₀ k J N : ℕ) (L : List Segment) : Prop where
  bounded : ∀ s ∈ L, s.v ≤ N
  valid : ∀ s ∈ L, s.Valid x η k₀ k
  ordered : L.Pairwise (Segment.Before J)

/-- Short charge c or the actual increment in (3), in base-two units. -/
def Segment.cost (x : ℕ → ℝ) (c τ : ℝ) (s : Segment) : ℝ :=
  if s.long then (x s.v - x s.u) / 2 - τ * ((s.v : ℝ) - s.u) else c

def totalCost (x : ℕ → ℝ) (c τ : ℝ) (L : List Segment) : ℝ :=
  (L.map (Segment.cost x c τ)).sum

def longCount (L : List Segment) : ℕ := (L.filter (·.long)).length

def shortCount (L : List Segment) : ℕ := (L.filter (fun s => !s.long)).length

/-- Sum of the actual increments on the long intervals. -/
def longGain (x : ℕ → ℝ) (L : List Segment) : ℝ :=
  (L.map fun s => if s.long then x s.v - x s.u else 0).sum

variable {x : ℕ → ℝ} {η c τ : ℝ} {k₀ k J N : ℕ} {s : Segment} {L : List Segment}

theorem Segment.Valid.lt (hs : s.Valid x η k₀ k) (hk₀ : 0 < k₀) (hk : 0 < k) :
    s.u < s.v := by
  unfold Valid at hs
  split at hs <;> omega

theorem Segment.Valid.record (hs : s.Valid x η k₀ k) (hη : 0 ≤ η) :
    IsRecord x (5/6) s.v := by
  unfold Valid at hs
  split at hs
  · exact hs.2.of_le (by linarith only [hη])
  · exact hs.2

theorem admissible_nil : Admissible x η k₀ k J N [] :=
  ⟨by simp, by simp, .nil⟩

theorem Admissible.mono (h : Admissible x η k₀ k J N L) {M : ℕ} (hNM : N ≤ M) :
    Admissible x η k₀ k J M L :=
  ⟨fun s hs => (h.bounded s hs).trans hNM, h.valid, h.ordered⟩

theorem Admissible.tail (h : Admissible x η k₀ k J N (s :: L)) :
    Admissible x η k₀ k J s.u L := by
  obtain ⟨hb, ho⟩ := List.pairwise_cons.mp h.ordered
  exact ⟨fun t ht => (hb t ht).1, fun t ht => h.valid t (.tail _ ht), ho⟩

theorem Admissible.sublist (h : Admissible x η k₀ k J N L)
    {M : List Segment} (hML : M.Sublist L) : Admissible x η k₀ k J N M :=
  ⟨fun s hs => h.bounded s (hML.subset hs), fun s hs => h.valid s (hML.subset hs),
    h.ordered.sublist hML⟩

theorem totalCost_cons : totalCost x c τ (s :: L) = s.cost x c τ + totalCost x c τ L := by
  simp [totalCost]

theorem totalCost_append (L M : List Segment) :
    totalCost x c τ (L ++ M) = totalCost x c τ L + totalCost x c τ M := by
  simp [totalCost]

theorem longCount_append (L M : List Segment) :
    longCount (L ++ M) = longCount L + longCount M := by
  simp [longCount]

theorem shortCount_append (L M : List Segment) :
    shortCount (L ++ M) = shortCount L + shortCount M := by
  simp [shortCount]

theorem longGain_append (L M : List Segment) :
    longGain x (L ++ M) = longGain x L + longGain x M := by
  simp [longGain]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
