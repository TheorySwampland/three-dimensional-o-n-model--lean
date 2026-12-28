module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Definition
import Mathlib.Tactic.Linarith

/-! The exponentially weighted supremum of a bounded nonnegative signal
on a half-line. No regularity of the signal is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed

open Set

/-- The real-axis envelope with weight of rate `ν` and lower cutoff `t₀`. -/
def exponential (b : ℝ → ℝ) (t₀ ν t : ℝ) : ℝ :=
  ⨆ s : Ici t₀, Real.exp (-ν * |(s : ℝ) - t|) * b s

variable {b : ℝ → ℝ} {t₀ ν B : ℝ}

private theorem exponential_bounded (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) (t : ℝ) :
    BddAbove (range fun s : Ici t₀ => Real.exp (-ν * |(s : ℝ) - t|) * b s) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact (mul_le_of_le_one_left (hb s s.property) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (abs_nonneg _)))).trans (hB s s.property)

theorem le_exponential (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) (t : ℝ) {s : ℝ} (hs : t₀ ≤ s) :
    Real.exp (-ν * |s - t|) * b s ≤ exponential b t₀ ν t :=
  le_ciSup (exponential_bounded hν hb hB t) ⟨s, hs⟩

theorem exponential_nonneg (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) (t : ℝ) : 0 ≤ exponential b t₀ ν t :=
  (mul_nonneg (Real.exp_pos _).le (hb t₀ le_rfl)).trans (le_exponential hν hb hB t le_rfl)

theorem exponential_le (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) (t : ℝ) : exponential b t₀ ν t ≤ B := by
  apply ciSup_le
  intro s
  exact (mul_le_of_le_one_left (hb s s.property) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (abs_nonneg _)))).trans (hB s s.property)

/-- Moving the center of the window costs at most the exponential of
the displacement, regardless of where the supremum is approached. -/
theorem exponential_le_mul (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) (s t : ℝ) :
    exponential b t₀ ν s ≤ Real.exp (ν * |s - t|) * exponential b t₀ ν t := by
  apply ciSup_le
  intro u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_exponential hν hb hB t u.property)
    (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (hb u u.property)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (abs_sub_le (u : ℝ) s t) hν]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
