module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Step
import Mathlib.Tactic.FieldSimp

/-! The corrected table after one report: the moments are multiplied by the posterior
weight, the cumulants up to a finite order are removed again. The formal part of
positive/change.md (3) and positive/companion.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series

variable {J : Type} [Fintype J] [DecidableEq J] (p : Finset J → Prop) [DecidablePred p]

/-- The moments after the report `y` with the mean `ρ`, from the moments `N` and the moments
`Nr` with the signal as an additional factor. -/
def after (y ρ : ℝ) (N Nr : Series J ℝ) : Series J ℝ := const (1 + y*ρ)⁻¹ * (N + const y * Nr)

/-- The coefficient of the logarithm of the generating function. -/
def slope (ρ : ℝ) (M Mr : Series J ℝ) : Series J ℝ := expo (-loga M) * (Mr - const ρ * M)

/-- The table with the cumulants in `p` removed. -/
def corrected (M N : Series J ℝ) : Series J ℝ := expo (-cut p (loga M)) * N

variable {y ρ : ℝ} {M Mr N Nr : Series J ℝ}

omit [Fintype J] in
theorem after_eq (hy : y^2 = 1) (hρ : |ρ| < 1) (N Nr : Series J ℝ) :
    after y ρ N Nr = N + const ((y-ρ)/(1-ρ^2)) * (Nr - const ρ * N) := by
  have h1 : 1 + y*ρ ≠ 0 := by
    intro h
    have h2 : (y*ρ)^2 = 1 := by rw [show y*ρ = -1 by linarith]; norm_num
    rw [mul_pow, hy, one_mul, ← sq_abs] at h2
    nlinarith [abs_nonneg ρ]
  have h2 : 1 - ρ^2 ≠ 0 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  have h3 : (1 + y*ρ)⁻¹ * y = (y-ρ)/(1-ρ^2) := by
    rw [inv_mul_eq_div, div_eq_div_iff h1 h2]; linear_combination (-ρ) * hy
  have h4 : (1 + y*ρ)⁻¹ = 1 - (y-ρ)/(1-ρ^2) * ρ := by
    rw [← h3]; field_simp; ring
  rw [after, mul_add, ← mul_assoc, ← map_mul, h3, h4, map_sub, map_one, map_mul]
  ring

omit [Fintype J] in
theorem expo_loga_unit (hM : M ∅ = 1) : expo (loga M) = M := by
  rw [expo_loga]
  ext B
  rw [unital]
  split_ifs with h
  · rw [h, hM]
  · rfl

omit [Fintype J] in
theorem slope_empty (hM : M ∅ = 1) (hr : Mr ∅ = ρ) : slope ρ M Mr ∅ = 0 := by
  rw [slope, Series.mul_empty, Series.sub_apply, const_mul_apply, hM, hr, mul_one, sub_self, mul_zero]

omit [Fintype J] in
/-- The logarithm of the generating function after a report. -/
theorem loga_after (hy : y^2 = 1) (hρ : |ρ| < 1) (hM : M ∅ = 1) (hr : Mr ∅ = ρ)
    {B : Finset J} (hB : B.Nonempty) : loga (after y ρ M Mr) B =
      (loga M + loga (const ((y-ρ)/(1-ρ^2)) * slope ρ M Mr) : Series J ℝ) B := by
  have h0 : (const ((y-ρ)/(1-ρ^2)) * slope ρ M Mr : Series J ℝ) ∅ = 0 := by
    rw [const_mul_apply, slope_empty hM hr, mul_zero]
  have h1 : after y ρ M Mr ∅ = 1 := by
    rw [after_eq hy hρ, Series.add_apply, const_mul_apply, Series.sub_apply, const_mul_apply, hM,
      hr]
    ring
  refine expo_injective ?_ B hB
  have h2 : expo (loga (const ((y-ρ)/(1-ρ^2)) * slope ρ M Mr)) =
      1 + const ((y-ρ)/(1-ρ^2)) * slope ρ M Mr := by
    rw [expo_loga]
    ext B
    rw [unital, Series.add_apply, Series.one_apply]
    split_ifs with h
    · rw [h, h0, add_zero]
    · rw [zero_add]
  have h3 : M * expo (-loga M) = 1 := by
    have h4 := expo_neg_mul (loga M)
    rwa [expo_loga_unit hM, mul_comm] at h4
  rw [expo_loga_unit h1, expo_add, expo_loga_unit hM, h2, after_eq hy hρ, slope]
  linear_combination (-(const ((y-ρ)/(1-ρ^2)) * (Mr - const ρ * M))) * h3

omit [Fintype J] in
/-- The exact corrected table after a report. -/
theorem corrected_after (hy : y^2 = 1) (hρ : |ρ| < 1) (hM : M ∅ = 1) (hr : Mr ∅ = ρ) :
    corrected p (after y ρ M Mr) (after y ρ N Nr) =
      expo (-cut p (loga (const ((y-ρ)/(1-ρ^2)) * slope ρ M Mr))) *
        (corrected p M N + const ((y-ρ)/(1-ρ^2)) *
          (corrected p M Nr - const ρ * corrected p M N)) := by
  have h1 : expo (-cut p (loga (after y ρ M Mr))) = expo (-cut p (loga M)) *
      expo (-cut p (loga (const ((y-ρ)/(1-ρ^2)) * slope ρ M Mr))) := by
    rw [← expo_add]
    ext B
    refine expo_congr fun A _ hA => ?_
    have h2 := loga_after hy hρ hM hr hA
    simp only [Series.add_apply, Series.neg_apply, cut] at h2 ⊢
    split_ifs
    · rw [h2]; ring
    · ring
  rw [corrected, h1, after_eq hy hρ N Nr]
  simp only [corrected]
  ring

/-- The noise coefficient of the corrected table. -/
def noiseTerm (ρ : ℝ) (M Mr N Nr : Series J ℝ) : Series J ℝ :=
  corrected p M Nr - const ρ * corrected p M N - cut p (slope ρ M Mr) * corrected p M N

/-- The drift of the corrected table. -/
def driftTerm (ρ : ℝ) (M Mr N Nr : Series J ℝ) : Series J ℝ :=
  cut p (slope ρ M Mr) * noiseTerm p ρ M Mr N Nr + const (1/2) *
    ((cut p (slope ρ M Mr) * cut p (slope ρ M Mr) -
      cut p (cut p (slope ρ M Mr) * cut p (slope ρ M Mr))) * corrected p M N)

/-- One report moves a corrected table by the noise and the drift up to a cubic remainder. -/
theorem table_step (hp : Hereditary p) : ∃ C, 0 ≤ C ∧ ∀ {y ρ e s : ℝ} {M Mr N Nr : Series J ℝ},
    y^2 = 1 → M ∅ = 1 → Mr ∅ = ρ → |ρ| ≤ e → e ≤ 1/4 → ell (slope ρ M Mr) ≤ e →
    ell (corrected p M N) ≤ s → ell (corrected p M Nr - const ρ * corrected p M N) ≤ e * s →
      ell (corrected p (after y ρ M Mr) (after y ρ N Nr) - (corrected p M N +
        const (y-ρ) * noiseTerm p ρ M Mr N Nr - driftTerm p ρ M Mr N Nr)) ≤ C * (e^3 * s) := by
  obtain ⟨C,hC,h⟩ := step_bound p hp
  refine ⟨C,hC,fun {y ρ e s M Mr N Nr} hy hM hr hρ he hb hs hh => ?_⟩
  have hρ1 : |ρ| < 1 := by linarith
  have hy1 : |y| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hy, Real.sqrt_one]
  let d : Move J :=
    { b := slope ρ M Mr
      Γ := corrected p M N
      h := corrected p M Nr - const ρ * corrected p M N
      ε := y - ρ
      ρ := ρ
      e := e
      s := s
      e_nonneg := (abs_nonneg _).trans hρ
      e_le := he
      s_nonneg := (ell_nonneg _).trans hs
      mean := hρ
      noise := (abs_sub y ρ).trans (by linarith)
      square := by linear_combination hy
      start := slope_empty hM hr
      size_b := hb
      size_table := hs
      size_h := hh }
  have h1 := h d
  rw [corrected_after p hy hρ1 hM hr]
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
