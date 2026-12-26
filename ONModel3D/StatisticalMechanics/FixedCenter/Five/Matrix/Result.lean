module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.AlmostEverywhere
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Replica
import Mathlib.Tactic

/-! Concrete mixers for the first observation and for adjacent noise levels. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Real

variable {ι R : Type*} [Fintype ι] [Fintype R] {u : (ι → ℝ) → ι → ℝ} {D D' s : ℝ}

/-- The amplitude can be fixed as soon as an upper bound for the additional
curvature from changing coordinates is known. -/
def amplitude (D : ℝ) := 1 / (2 * (3 + D))

theorem amplitude_pos (hD : 0 ≤ D) : 0 < amplitude D := by unfold amplitude; positivity

theorem amplitude_eq (hD : 0 ≤ D) : 1 / (2 * amplitude D) = 3 + D := by
  unfold amplitude
  field_simp

theorem FieldBound.mono (h : FieldBound u s D) (hD : D ≤ D') : FieldBound u s D' :=
  ⟨h.nonneg.trans hD, h.upper.mono (by gcongr), h.lower.mono (by gcongr)⟩

variable [Nonempty R] [DecidableEq R]

theorem initial_dissipative_at (hD : 0 ≤ D) (s : ℝ) :
    Dissipative (initial R (amplitude D) (orientation s)) (3 + D) := by
  simpa only [amplitude_eq hD] using
    initial_dissipative (R := R) (amplitude_pos hD) (orientation_sq s)

theorem increment_dissipative_at (hD : 0 ≤ D) (s : ℝ) :
    Dissipative (increment R (amplitude D) (orientation s)) (3 + D) := by
  simpa only [amplitude_eq hD] using
    increment_dissipative (R := R) (amplitude_pos hD) (orientation_sq s)

variable [DecidableEq ι]

theorem initial_displacement_none (a s : ℝ) (u : (ι → ℝ) → ι → ℝ)
    (x : Option R × ι → ℝ) (i : ι) :
    displacement (initial R a (orientation s)) s u x (none, i) =
      a * √(Fintype.card R : ℝ) * average (fun b => u (replica x (some b)) i) -
        a * orientation s * u (replica x none) i := by
  rw [displacement_apply]
  exact initial_none a (orientation_sq s) _

theorem increment_displacement_none (a s : ℝ) (u : (ι → ℝ) → ι → ℝ)
    (x : Option (R ⊕ R) × ι → ℝ) (i : ι) :
    displacement (increment R a (orientation s)) s u x (none, i) =
      a * zeroScale R * √((Fintype.card R : ℝ) / 2) *
        (average (fun b => u (replica x (some (.inl b))) i) -
          average (fun b => u (replica x (some (.inr b))) i)) -
        a * orientation s * (u (replica x none) i - average (fun b => u (replica x b) i)) := by
  rw [displacement_apply]
  exact increment_none a (orientation_sq s) _

theorem increment_sum_sq_le (hD : 0 ≤ D) (s : ℝ) (u : (ι → ℝ) → ι → ℝ)
    (x : Option (R ⊕ R) × ι → ℝ) :
    (∑ b, ∑ i, displacement (increment R (amplitude D) (orientation s)) s u x (b, i) ^ 2) ≤
      ∑ b, ∑ i, (u (replica x b) i - u (replica x none) i) ^ 2 :=
  (increment_dissipative_at hD s).sum_sq_displacement_sub_le (by linarith)
    (increment_const _ _) s u x none

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
