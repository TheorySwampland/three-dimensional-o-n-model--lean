module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Input

/-! The first coordinate of a read pendant comes before every other coordinate on the same visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

theorem index_cases {g : Index T R m → Prop} (h₁ : ∀ i k, g (start i k))
    (h₂ : ∀ i k, g (last i k)) (j : Index T R m) : g j := by
  obtain ⟨x,k⟩ := j
  cases x with
  | inl i => exact h₁ i k
  | inr i => exact h₂ i k

@[simp] theorem start_lt {i j : Slot T R} {k l : Fin (m+1)} :
    start i k < start j l ↔ i < j ∨ i = j ∧ k < l := by
  simp [start, Sum.inlₗ,Prod.Lex.toLex_lt_toLex]

@[simp] theorem last_lt {i j : Position T} {k l : Fin (m+1)} :
    last i k < (last j l : Index T R m) ↔ i < j ∨ i = j ∧ k < l := by
  simp [last,Sum.inrₗ,Prod.Lex.toLex_lt_toLex]

@[simp] theorem start_lt_last (i : Slot T R) (j : Position T) (k l : Fin (m+1)) :
    start i k < last j l :=
  Prod.Lex.left _ _ (Sum.Lex.inl_lt_inr _ _)

theorem vertex_injective : Function.Injective (vertex (T := T)) :=
  (Fintype.equivFin (Vertex T)).symm.injective

theorem start_inj {i j : Slot T R} {k l : Fin (m+1)} (he : start i k = start j l) :
    i = j ∧ k = l := by simpa [start, Sum.inlₗ] using he

theorem last_inj {i j : Position T} {k l : Fin (m+1)}
    (he : last i k = (last j l : Index T R m)) : i = j ∧ k = l := by
  simpa [last, Sum.inrₗ] using he

@[simp] theorem coord_start (i : Slot T R) (k : Fin (m+1)) :
    (V.scheme ω).coord (start i k) = (V.place i, V.axes k) := rfl

@[simp] theorem act_start (i : Slot T R) (k : Fin (m+1)) :
    (V.scheme ω).act (start i k) = V.pick ω i := rfl

@[simp] theorem coord_last (i : Position T) (k : Fin (m+1)) :
    (V.scheme ω).coord (last i k) = (vertex i, V.axes k) := rfl

@[simp] theorem act_last (i : Position T) (k : Fin (m+1)) :
    (V.scheme ω).act (last i k) = V.rest ω (vertex i) := rfl

@[simp] theorem mem_past [DecidableEq T] {v : Vertex T} {i : Slot T R} :
    v ∈ V.past ω i z ↔ ∃ j < i, V.place j = v ∧ z ∈ V.pick ω j :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem coordinate_fixed (V : Test T C R m) (ω ω' : Tape T R) (j : Index T R m) :
    (V.scheme ω).coord j = (V.scheme ω').coord j := rfl
end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
