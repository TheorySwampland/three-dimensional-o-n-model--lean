module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Plan

/-! At most one decision at a site, with every cutoff tested before reading the coin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (ω : Tape T R)
  (σ : Vertex T → Spin N)

/-- The statistic tested at this visit. -/
def statistic (a b : Fin N) (i : Slot T R) (σ : Vertex T → Spin N) : ℝ :=
  let s := σ (.inr (P.site i))
  if P.byTwo (stage i) then s.val a ^ 2 - s.val b ^ 2 else s.val a

open Classical in
def seen (i : Slot T R) (f : ∀ j : Slot T R, j < i → Prop) : Finset (Vertex T) :=
  Finset.univ.filter fun v => ∃ j, ∃ h : j < i, v = .inr (P.site j) ∧ f j h ∧ P.bit ω j = true

def accept : Slot T R → Prop := wellFounded_lt.fix (C := fun _ : Slot T R => Prop) fun i f =>
  (∀ j, ∀ h : j < i, P.site j = P.site i → ¬f j h) ∧
    P.lower (stage i) ≤ look hab H (statistic P a b i) (seen P ω i f) σ

def read (i : Slot T R) := seen P ω i (fun j _ => accept hab H P ω σ j)

def enter (i : Slot T R) : Prop :=
  ∀ j, j < i → P.site j = P.site i → ¬accept hab H P ω σ j

def picked (i : Slot T R) : Prop := accept hab H P ω σ i ∧ P.bit ω i = true

def settled (x : T) : Prop := ∃ i, P.site i = x ∧ accept hab H P ω σ i

theorem accept_iff (i : Slot T R) :
    accept hab H P ω σ i ↔ enter hab H P ω σ i ∧
      P.lower (stage i) ≤ look hab H (statistic P a b i) (read hab H P ω σ i) σ := by
  conv_lhs => unfold accept; rw [WellFounded.fix_eq]
  rfl

theorem mem_read (i : Slot T R) (v : Vertex T) :
    v ∈ read hab H P ω σ i ↔ ∃ j < i, v = .inr (P.site j) ∧ picked hab H P ω σ j := by
  simp [read, seen, picked, and_assoc, and_left_comm, and_comm]

theorem accept_unique {i j : Slot T R} (hi : accept hab H P ω σ i)
    (hj : accept hab H P ω σ j) (he : P.site i = P.site j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (((accept_iff hab H P ω σ j).mp hj).1 i h he hi)
  · exact h
  · exact False.elim (((accept_iff hab H P ω σ i).mp hi).1 j h he.symm hj)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
