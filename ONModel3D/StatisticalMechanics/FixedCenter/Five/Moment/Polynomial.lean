module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Inverse
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp

/-! A weighted Markov estimate for the low-degree part of the two angular series.
A polynomial of degree at most `2K` stays above half its maximum absolute value
on an interval of length comparable to `(1+K)⁻²`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory Set Polynomial

def markovFactor (m : ℕ) : ℝ := 512 * (32 * 128 : ℝ) ^ m

theorem markovFactor_pos (m : ℕ) : 0 < markovFactor m := by unfold markovFactor; positivity

private def width (K : ℕ) : ℝ := 1 / (32 * (1 + (K : ℝ)) ^ 2)

private theorem width_pos (K : ℕ) : 0 < width K := by unfold width; positivity

private theorem width_le (K : ℕ) : width K ≤ 1 := by
  rw [width, div_le_one (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) K]

private theorem width_identity (K m : ℕ) :
    markovFactor m * (1 + (K : ℝ)) ^ (2 * (m+1)) *
      ((width K / 8 * (1/2)) * (width K / 128) ^ m) = 1 := by
  have h₁ : 512 * (1 + (K:ℝ)) ^ 2 * (width K / 8 * (1/2)) = 1 := by
    unfold width
    field_simp
    norm_num
  have h₂ : 32 * 128 * (1 + (K:ℝ)) ^ 2 * (width K / 128) = 1 := by
    unfold width
    field_simp
  calc
    _ = 512 * (1 + (K:ℝ)) ^ 2 * (width K / 8 * (1/2)) *
        (32 * 128 * (1 + (K:ℝ)) ^ 2 * (width K / 128)) ^ m := by
      unfold markovFactor
      rw [pow_mul, pow_succ]
      simp only [mul_pow]
      ring
    _ = 1 := by rw [h₁, h₂, one_pow, one_mul]

variable {P : ℝ[X]} {K : ℕ}

private theorem near_max (hP : P.natDegree ≤ K+K) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hm : ∀ v ∈ Icc (0:ℝ) 1, |P.eval v| ≤ |P.eval u|) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (hd : |v-u| ≤ width K) : (1/2) * |P.eval u| ≤ |P.eval v| := by
  rcases (abs_nonneg (P.eval u)).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact abs_nonneg _
  have hs : Slope.Regular (fun t => P.eval t) (fun t => P.derivative.eval t) :=
    ⟨fun t _ => (P.derivative.hasDerivAt t).continuousAt.continuousWithinAt,
      fun t _ => (P.hasDerivAt t).hasDerivWithinAt⟩
  have h := hs.diff_le (fun t ht => Slope.markov hP hp hm ht) hu hv
  have he : 4 * ((K+K:ℕ):ℝ) ^ 2 * width K ≤ 1/2 := by
    rw [width, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hb := h.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  linarith only [hb, mul_le_mul_of_nonneg_right he hp.le, abs_sub_abs_le_abs_sub (P.eval u) (P.eval v),
    abs_sub_comm (P.eval u) (P.eval v)]

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {B : ℝ} {Y : Ω → ℝ}

/-- Control every evaluation of a polynomial by its absolute integral weighted
with the squared radius. -/
theorem Radius.polynomial (h : Radius μ Y m B) (hP : P.natDegree ≤ K+K)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |P.eval x| ≤ markovFactor m * (1 + (K : ℝ)) ^ (2 * (m+1)) *
      ∫ ω, Y ω * |P.eval (Y ω)| ∂μ := by
  have hc : Continuous fun z => |P.eval z| := continuous_iff_continuousAt.mpr fun x => (P.hasDerivAt x).continuousAt.abs
  obtain ⟨u, hu, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  let Z (ω : Ω) := Y ω * |P.eval (Y ω)|
  have hi : Integrable Z μ :=
    (h.cont.mul (hc.comp h.cont)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hn : 0 ≤ᵐ[μ] Z := .of_forall fun ω => mul_nonneg (h.mem ω).1 (abs_nonneg _)
  let A := width K / 8 * ((1/2) * |P.eval u|)
  have hw := width_pos K
  have hl : (width K / 128) ^ m ≤ μ.real {ω | A ≤ Z ω} := by
    refine (h.lower u hu _ hw (width_le K)).trans (measureReal_mono ?_)
    intro ω hω
    exact mul_le_mul hω.1 (near_max hP hu (fun _ hy => hmax hy) (h.mem ω) hω.2)
      (by positivity) (h.mem ω).1
  have hi' := (mul_le_mul_of_nonneg_left hl (by unfold A; positivity : 0 ≤ A)).trans
    (mul_meas_ge_le_integral_of_nonneg hn hi A)
  have := markovFactor_pos m
  refine (hmax hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hi' (by positivity)))
  exact le_of_eq (by
    unfold A
    linear_combination -|P.eval u| * width_identity K m)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
