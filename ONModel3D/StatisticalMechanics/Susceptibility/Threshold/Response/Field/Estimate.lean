module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field.Word
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window.Decay

/-! A bounded complex coefficient on each labelled leg costs only its
supremum norm. No regularity in either the position or the index of the
test enters the estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field

open Filter PhaseDiagram Synchronous Window QuantumFieldTheory.SpinField
open NonGaussian.Threshold (beta_pos)
open scoped ComplexConjugate Topology

variable {d R k : ℕ} {β b D C ρ : ℝ} {p : XY.Charge Site}

private theorem coef_le {w : Weight d R} (hw : ∀ i, ‖w i‖ ≤ D) (P : Tuple d R k) :
    ‖coef w P‖ ≤ D^k := by
  rw [coef, norm_prod]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => ‖w (P i)‖) (g := fun _ => D)
      (fun i _ => norm_nonneg _) (fun i _ => hw (P i))

theorem diagonal_le (hβ : 0 ≤ β) (p : XY.Charge Site) {w : Weight d R} (hw : ∀ i, ‖w i‖ ≤ D)
    (hD : 0 ≤ D) (k : ℕ) :
    |mark β p (word w k k)| ≤ (D^2)^k * ∑ P : Tuple d R k, ∑ N : Tuple d R k, entry β p P N := by
  simp only [word, map_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun N _ => ?_))
  rw [mark_atom hβ, abs_mul]
  change |(coef w P * conj (coef w N)).re| * |entry β p P N| ≤ _
  rw [abs_of_nonneg (entry_nonneg hβ p P N)]
  apply mul_le_mul_of_nonneg_right _ (entry_nonneg hβ p P N)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, ← pow_mul, mul_comm 2 k, pow_mul, sq]
  exact mul_le_mul (coef_le hw P) (coef_le hw N) (norm_nonneg _) (pow_nonneg hD _)

variable [NonGaussian.IsBoundaryPhase β]

theorem scaled_le (hR : 0 < R) {z : ℝ}
    (hz : z^2 * (boxSum (XY.freeState β) R / (R:ℝ)^3) ≤ C)
    (p : XY.Charge Site) {w : Weight d R} (hw : ∀ i, ‖w i‖ ≤ D) (hD : 0 ≤ D) (k : ℕ) :
    |(z / (R:ℝ)^3)^(k+k) * mark β p (word w k k)| ≤
      (C * D^2)^k * (cov (XY.freeState β) (uniform d R k) (cosine p) / scale β R k) := by
  have hβ := (beta_pos (β := β)).le
  have h₁ : 0 < scale β R k := scale_pos hR k
  have h₂ : 0 ≤ boxSum (XY.freeState β) R := (NonGaussian.Threshold.boxSum_pos
    (NonGaussian.Threshold.free_boundary (β := β)) R).le
  have h₃ : ((z / (R:ℝ)^3)^2)^k * (D^2)^k * scale β R k ≤
      (C * D^2)^k * (factor R k)⁻¹ := by
    rw [scale, factor, ← inv_pow, ← mul_pow _ _ k, ← mul_pow _ _ k, ← mul_pow _ _ k]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = (z^2 * (boxSum (XY.freeState β) R / (R:ℝ)^3)) * D^2 * (((R:ℝ)^3)^2)⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hz (sq_nonneg D)) (by positivity)
  rw [uniform_cov, abs_mul, ← two_mul k, pow_mul, abs_of_nonneg (by positivity :
    0 ≤ ((z / (R:ℝ)^3)^2)^k)]
  refine (mul_le_mul_of_nonneg_left (diagonal_le hβ p hw hD k) (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ h₁).mpr h₃)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => entry_nonneg hβ _ _ _)

theorem diagonal (h : Regular family b β) (hb : 0 ≤ b)
    (hp : ∀ z : Circle, p (fun _ => z) = 1) {z : ℕ → ℝ}
    (hz : ∀ᶠ n : ℕ in atTop, z n ^ 2 * (boxSum (XY.freeState β) (2^n) / ((2:ℝ)^n)^3) ≤ C)
    {w : ∀ n : ℕ, Weight d (2^n)} (hw : ∀ n i, ‖w n i‖ ≤ D) (hD : 0 ≤ D)
    (k : ℕ) (hρ : ρ < 3) :
    Tendsto (fun n : ℕ => ((2:ℝ)^n)^ρ * ((z n / ((2:ℝ)^n)^3)^(k+k) *
      mark β p (word (w n) k k))) atTop (𝓝 0) := by
  have ht := (Window.decay h hb hp d k hρ).const_mul ((C * D^2)^k)
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hz] with n hn
  simp only [Function.comp_apply, abs_mul (((2:ℝ)^n) ^ ρ), abs_of_pos
    (by positivity : 0 < ((2:ℝ)^n)^ρ)]
  rw [mul_left_comm ((C * D^2)^k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu : z n ^ 2 * (boxSum (XY.freeState β) (2^n) / ((↑(2^n:ℕ)):ℝ)^3) ≤ C := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hn
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    scaled_le (by positivity) hu p (hw n) hD k

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field
