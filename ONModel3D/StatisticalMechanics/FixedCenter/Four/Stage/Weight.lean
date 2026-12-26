module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Signal

/-! Weights at the entrance and on a prescribed tail of an observable.
Only the current history is used to determine either event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage

open Moderate Scan Precise
open Moderate.Variance (Tame tame_look tame_const)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)
open scoped Classical

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}

theorem weight_tame {w : Table T R N} (hw : Weight hab H P j w) (x : T) (ω : Tape T R) :
    Tame (w x ω) := by
  refine ⟨hw.measurable x ω, 1, fun σ => ?_⟩
  rw [abs_of_nonneg (hw.nonneg x ω σ)]
  exact hw.le_one x ω σ

theorem entry_weight (hab : a ≠ b) (hH : Continuous H) (P : Plan T R) (j : Fin R) :
    Weight hab H P j (entrance hab H P j) := by
  constructor
  · exact fun x ω => (Variance.tame_test (measurableSet_enter hab H P ω (P.atSite j x) hH)).1
  · intro x ω σ
    unfold entrance
    split <;> norm_num
  · intro x ω σ
    unfold entrance
    split <;> norm_num
  · intro x ω σ τ hs
    have he := (earlier hab H P ω σ ω τ (P.atSite j x) (fun _ _ => rfl) hs).2.1
    simp only [entrance, he]

def tail (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (j : Fin R)
    (F : Table T R N) (z : ℝ) : Table T R N := fun x ω σ =>
  if z ≤ F x ω σ then entrance hab H P j x ω σ else 0

theorem tail_weight (hH : Continuous H) {F : Table T R N} (hF : Signal hab H P j F) (z : ℝ) :
    Weight hab H P j (tail hab H P j F z) := by
  have hw := entry_weight hab hH P j
  constructor
  · exact fun x ω => Measurable.ite (measurableSet_le measurable_const (hF.tame x ω).1)
      (hw.measurable x ω) measurable_const
  · intro x ω σ
    unfold tail
    split
    · exact hw.nonneg _ _ _
    · exact le_rfl
  · intro x ω σ
    unfold tail
    split
    · exact hw.le_one _ _ _
    · exact zero_le_one
  · intro x ω σ τ hs
    rw [tail, hF.known x ω σ τ hs, hw.known x ω σ τ hs]
    rfl

theorem tail_le (hH : Continuous H) (F : Table T R N) (z : ℝ) :
    tail hab H P j F z ≤ entrance hab H P j := by
  intro x ω σ
  unfold tail
  split
  · exact le_rfl
  · exact (entry_weight hab hH P j).nonneg _ _ _

def dev (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (j : Fin R) (M : ℝ) :
    Table T R N := fun x ω σ => |X hab H P j x ω σ - M|

theorem signal_dev (hab : a ≠ b) (hH : Continuous H) (P : Plan T R) (j : Fin R) (M : ℝ) :
    Signal hab H P j (dev hab H P j M) := by
  have hX := signal_X hab hH P j
  constructor
  · intro x ω
    obtain ⟨hm, C, hC⟩ := tame_sub (hX.tame x ω) M
    exact ⟨hm.abs, C, fun σ => by simpa only [dev, abs_abs] using hC σ⟩
  · intro x ω σ τ hs
    rw [dev, hX.known x ω σ τ hs]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage
end
