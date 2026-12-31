module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Paint every other interval first. The two adjacent painted pieces then have equal height on each remaining buffer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Set
open scoped Topology
variable {a x u : ℝ} {i j m n : ℕ}

def even (a : ℝ) (n : ℕ) :=
  {x | ∃ i < n, x ∈ Icc (span a i) (2*span a i)}

def filled (a : ℝ) (n m : ℕ) :=
  even a n ∪ {x | ∃ i < m, x ∈ Icc (2*span a i) (4*span a i)}

def buffer (l : ℝ) := Ioo (3/4*l) (9/4*l)

theorem even_step (a : ℝ) (n : ℕ) :
    even a (n+1) = even a n ∪ Icc (span a n) (2*span a n) := by
  ext x
  constructor
  · rintro ⟨i,hi,h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact .inl ⟨i,hi,h⟩
    · exact .inr h
  · rintro (⟨i,hi,h⟩|h)
    · exact ⟨i,by omega,h⟩
    · exact ⟨n,by omega,h⟩

theorem filled_step (a : ℝ) (n m : ℕ) :
    filled a n (m+1) = filled a n m ∪ Icc (2*span a m) (2*(2*span a m)) := by
  rw [show 2*(2*span a m) = 4*span a m by ring]
  ext x
  constructor
  · rintro (h|⟨i,hi,h⟩)
    · exact .inl (.inl h)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact .inl (.inr ⟨i,hi,h⟩)
    · exact .inr h
  · rintro (h|h)
    · rcases h with h|⟨i,hi,h⟩
      · exact .inl h
      · exact .inr ⟨i,by omega,h⟩
    · exact .inr ⟨m,by omega,h⟩

theorem even_clear (ha : 0 < a) (hx : x ∈ buffer (span a i)) : x ∉ even a i := by
  rintro ⟨j,hj,h⟩
  linarith only [span_gap ha hj,span_pos ha j,hx.1,h.2]

theorem filled_cover (ha : 0 < a) (hi : i < n)
    (hx : x ∈ buffer (2*span a i)) : x ∈ filled a (n+1) (i+1) := by
  have hp := span_pos ha i
  rcases le_total x (2*span a i) with hl|hl
  · exact .inl ⟨i,by omega,by linarith only [hx.1,hp],hl⟩
  rcases le_total x (4*span a i) with hr|hr
  · exact .inr ⟨i,by omega,hl,hr⟩
  refine .inl ⟨i+1,by omega,?_⟩
  rw [span_next]
  exact ⟨hr,by linarith only [hx.2,hp]⟩

theorem buffer_level (ha : 0 < a) (hx : x ∈ buffer (2*span a i)) : x ∈ landing a (i+1) := by
  rw [landing,span_next]
  exact ⟨by linarith only [hx.1],by linarith only [hx.2,span_pos ha i]⟩

theorem all_filled (_ha : 0 < a) : Icc a (2*span a n) ⊆ filled a (n+1) n := by
  induction n with
  | zero =>
    intro x hx
    exact .inl ⟨0,by decide,by simpa [span] using hx.1,hx.2⟩
  | succ n ih =>
    intro x hx
    rw [filled_step,filled,even_step a (n+1)]
    by_cases he : x ≤ 2*span a n
    · rcases ih ⟨hx.1,he⟩ with h|h
      · exact .inl (.inl (.inl h))
      · exact .inl (.inr h)
    rcases le_total x (span a (n+1)) with hl|hl
    · exact .inr ⟨(lt_of_not_ge he).le,by rw [span_next] at hl; linarith only [hl]⟩
    exact .inl (.inl (.inr ⟨hl,hx.2⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
