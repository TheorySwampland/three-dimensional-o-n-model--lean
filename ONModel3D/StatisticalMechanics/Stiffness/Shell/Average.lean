module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Measurable
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The average of the height times the potential over a box of radius l is small.
The marked kernel is symmetric, so the sum over the box is the sum over the
source of the potential of the box, which has the scale l,
continuity/scalar-variance/shell.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (Source bulk Moments)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The potential at two scales. -/
theorem bulk_scale (β : ℝ) (E : Axes N) {R l : ℕ} (hl : 1 ≤ l) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) (σ : SpinConfiguration N) :
    bulk β E R Q g x σ = (l:ℝ) ^ 2 / (R:ℝ) ^ 2 * bulk β E l Q g x σ := by
  have h : (l:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hl)
  rw [bulk, bulk, potential, potential, div_mul_div_comm, mul_left_comm, mul_div_mul_left _ _
    (pow_ne_zero 2 h)]

theorem source_card {L₀ R : ℕ} {Q : Finset Site} {g : Site → ℝ} (hR : 1 ≤ R)
    (h : Source L₀ R Q g) : (Q.card : ℝ) ≤ (2 * L₀ + 1) ^ 3 * R ^ 3 :=
  (by exact_mod_cast Finset.card_le_card h.inside : (Q.card : ℝ) ≤ (box (L₀ * R)).card).trans
    (Compact.box_card_le L₀ hR)

/-- The constant source on a box has the scale of the box. -/
theorem source_box (l : ℕ) : Source 1 l (box l) 1 :=
  ⟨by rw [one_mul], fun _ => by simp⟩

/-- The sum over the box is a sum over the source. -/
theorem abs_total_le (hβ : 0 ≤ β) (E : Axes N) {L₀ R l : ℕ} (hl : 1 ≤ l) {Q : Finset Site}
    {g : Site → ℝ} (h : Source L₀ R Q g) (σ : SpinConfiguration N) :
    |∑ x ∈ box l, height β 0 (amplitude E.p σ) x * bulk β E R Q g x σ| ≤
      (l:ℝ) ^ 2 / (R:ℝ) ^ 2 * ∑ y ∈ Q, |bulk β E l (box l) 1 y σ| := by
  have h1 := Strip.exchange hβ E R (box l) Q (fun _ => 1) g σ
  simp only [one_mul] at h1
  rw [h1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have h2 := Strip.height_mem hβ E σ y
  have h3 : bulk β E R (box l) (fun _ => 1) y σ = _ := bulk_scale β E hl (box l) 1 y σ
  rw [h3, abs_mul, abs_mul, abs_mul, abs_of_nonneg h2.1, abs_of_nonneg (by positivity :
    (0:ℝ) ≤ (l:ℝ) ^ 2 / (R:ℝ) ^ 2)]
  have h4 : 0 ≤ (l:ℝ) ^ 2 / (R:ℝ) ^ 2 * |bulk β E l (box l) 1 y σ| := by positivity
  calc _ ≤ 1 * (1 * ((l:ℝ) ^ 2 / (R:ℝ) ^ 2 * |bulk β E l (box l) 1 y σ|)) :=
        mul_le_mul (h.bound y) (mul_le_mul_of_nonneg_right h2.2 h4)
          (mul_nonneg h2.1 h4) zero_le_one
    _ = _ := by rw [one_mul, one_mul]

/-- shell.md (8). -/
theorem smallAverages (hβ : 0 ≤ β) (hm : Moments β E ν) : SmallAverages β E ν := by
  intro L₀ q
  obtain ⟨C, hC⟩ := hm 1 q
  have hC0 : 0 ≤ C := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) q).trans
    (hC 1 le_rfl _ _ (source_box 1) 0).2.2
  refine ⟨((2 * L₀ + 1) ^ 3) ^ q * C, fun R hR Q g hg l hl => ?_⟩
  have hl1 : 1 ≤ l := hR.trans hl
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl1
  rcases Q.eq_empty_or_nonempty with hQ | hQ
  · rcases q with _ | q
    · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]
      have := (hC 1 le_rfl _ _ (source_box 1) 0).2.2
      simpa using this
    · have h0 (x : Site) (σ : SpinConfiguration N) : bulk β E R Q g x σ = 0 := by
        subst hQ
        simp [bulk, potential]
      simp only [h0, mul_zero, Finset.sum_const_zero, zero_div, abs_zero, ne_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, not_false_eq_true, zero_pow, integral_zero]
      positivity
  have hc : (0:ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  let V (y : Site) (σ : SpinConfiguration N) : ℝ := |bulk β E l (box l) 1 y σ| ^ q
  have hV (y : Site) := hC l hl1 _ _ (source_box l) y
  have h1 (σ : SpinConfiguration N) :
      |(∑ x ∈ box l, height β 0 (amplitude E.p σ) x * bulk β E R Q g x σ) / (l:ℝ) ^ 3| ^ q ≤
        (Q.card / (R ^ 2 * l)) ^ q * ((∑ y ∈ Q, V y σ) / Q.card) := by
    have h2 := Compact.sum_pow_le Q hQ (fun y => abs_nonneg (bulk β E l (box l) 1 y σ)) q
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < l ^ 3)]
    calc _ ≤ ((l:ℝ) ^ 2 / (R:ℝ) ^ 2 * (∑ y ∈ Q, |bulk β E l (box l) 1 y σ|) / l ^ 3) ^ q :=
          pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (abs_total_le hβ E hl1 hg σ) (by positivity)) q
      _ = ((1 / (R ^ 2 * l)) ^ q) * ((∑ y ∈ Q, |bulk β E l (box l) 1 y σ|) ^ q * Q.card) / Q.card := by
          rw [mul_div_assoc _ _ (Q.card : ℝ), mul_div_cancel_right₀ _ hc.ne', ← mul_pow]
          congr 1
          field_simp
      _ ≤ ((1 / (R ^ 2 * l)) ^ q) * ((Q.card:ℝ) ^ q * ∑ y ∈ Q, V y σ) / Q.card := by gcongr
      _ = _ := by
          rw [← mul_assoc, ← mul_pow, mul_div_assoc]
          congr 2
          ring
  have hi : Integrable (fun σ => (Q.card / (R ^ 2 * l)) ^ q * ((∑ y ∈ Q, V y σ) / Q.card))
      ν.toMeasure :=
    ((integrable_finsetSum _ fun y _ => (hV y).2.1).div_const _).const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun σ => pow_nonneg (abs_nonneg _) q) hi
    (.of_forall h1)).trans ?_
  rw [integral_const_mul, integral_div, integral_finsetSum _ fun y _ => (hV y).2.1]
  have h3 : (∑ y ∈ Q, ∫ σ, V y σ ∂ν.toMeasure) / Q.card ≤ C := by
    rw [div_le_iff₀ hc, mul_comm C, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y _ => (hV y).2.2
  have h4 : (Q.card:ℝ) / (R ^ 2 * l) ≤ (2 * L₀ + 1) ^ 3 * (R / l) := by
    rw [div_le_iff₀ (by positivity)]
    refine (source_card hR hg).trans_eq ?_
    field_simp
  calc _ ≤ ((2 * L₀ + 1) ^ 3 * ((R:ℝ) / l)) ^ q * C :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h4 q) h3
          (div_nonneg (Finset.sum_nonneg fun y _ => integral_nonneg fun σ =>
            pow_nonneg (abs_nonneg _) q) hc.le) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
