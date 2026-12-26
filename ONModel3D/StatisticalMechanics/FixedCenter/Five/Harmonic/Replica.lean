module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Moment

/-! The exponential moment of the fourth harmonic is bounded by the
exponential moment of two independent second harmonics, centerstep/repeat.md.
This step works on every finite zero-field ferromagnetic graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open LeeYang (mean)
open Large.Angle (graphLaw graphLaw_probability mean_eq_integral)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {I E : Type} [Fintype I] [Fintype E]
  {u v : E → I} {J : E → ℝ}

def fourth (i j : Fin N) (s : Spin N) : ℝ := (coord i j s ^ 4).re

def coupled (i j : Fin N) (s t : Spin N) : ℝ :=
  (coord i j s ^ 2 * conj (coord i j t ^ 2)).re

theorem continuous_fourth (i j : Fin N) : Continuous (fourth i j) :=
  Complex.continuous_re.comp ((continuous_coord i j).pow 4)

theorem continuous_coupled (i j : Fin N) : Continuous (Function.uncurry (coupled i j)) :=
  Complex.continuous_re.comp ((((continuous_coord i j).comp continuous_fst).pow 2).mul
    (Complex.continuous_conj.comp (((continuous_coord i j).comp continuous_snd).pow 2)))

theorem continuous_coupled_sum (i j : Fin N) :
    Continuous fun z : (I → Spin N) × (I → Spin N) => ∑ x, coupled i j (z.1 x) (z.2 x) :=
  continuous_finsetSum _ fun x _ => (continuous_coupled i j).comp
    (f := fun z : (I → Spin N) × (I → Spin N) => (z.1 x, z.2 x))
    (((continuous_apply x).comp continuous_fst).prodMk ((continuous_apply x).comp continuous_snd))

theorem continuous_fourth_sum (i j : Fin N) :
    Continuous fun σ : I → Spin N => ∑ x, fourth i j (σ x) :=
  continuous_finsetSum _ fun x _ => (continuous_fourth i j).comp (continuous_apply x)

private theorem coefficient_le {n : ℕ} {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ 256 ^ n * b ^ 2)
    (hbc : b ^ 2 ≤ c) (t : ℝ) :
    t ^ n / n.factorial * a ≤ (256 * |t|) ^ n / n.factorial * c := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_pow, mul_comm ((256 : ℝ) ^ n), mul_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (show t ^ n ≤ |t| ^ n by rw [← abs_pow]; exact le_abs_self _) ha).trans
      (mul_le_mul_of_nonneg_left (hab.trans
        (mul_le_mul_of_nonneg_left hbc (by positivity))) (by positivity))) (by positivity)

theorem moment_overlap [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (t : ℝ) (n : ℕ) :
    let μ := graphLaw (exchange (N := N) u v J)
    t ^ n / n.factorial * (∫ σ, (2 * ∑ x, fourth i j (σ x)) ^ n ∂μ) ≤
      (256 * |t|) ^ n / n.factorial *
        ∫ z, (2 * ∑ x, coupled i j (z.1 x) (z.2 x)) ^ n ∂μ.prod μ := by
  classical
  let H := exchange (N := N) u v J
  let μ := graphLaw H
  have : IsProbabilityMeasure μ := graphLaw_probability (continuous_exchange u v J N)
  let Z (σ : I → Spin N) (x : I) := coord i j (σ x)
  let F (p : Fin n → I × Bool) (σ : I → Spin N) := word (Z σ) p
  let G (p : Fin n → I × Bool) (σ : I → Spin N) := (F p σ ^ 4).re
  let B (p : Fin n → I × Bool) (z : (I → Spin N) × (I → Spin N)) :=
    (F p z.1 ^ 2 * conj (F p z.2 ^ 2)).re
  have hF (p) : Continuous (F p) := continuous_word (Z := Z)
    (fun x => (continuous_coord i j).comp (continuous_apply x)) p
  have hG (p) : Integrable (G p) μ :=
    (Complex.continuous_re.comp ((hF p).pow 4)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hB (p) : Integrable (B p) (μ.prod μ) :=
    (Complex.continuous_re.comp ((((hF p).comp continuous_fst).pow 2).mul
      (Complex.continuous_conj.comp (((hF p).comp continuous_snd).pow 2)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have he (σ : I → Spin N) : (2 * ∑ x, fourth i j (σ x)) ^ n = ∑ p, G p σ := by
    exact (sum_re_pow (fun x => Z σ x ^ 4) n).trans (Finset.sum_congr rfl fun p _ =>
      congrArg Complex.re (word_pow (Z σ) p 4))
  have he' (z : (I → Spin N) × (I → Spin N)) :
      (2 * ∑ x, coupled i j (z.1 x) (z.2 x)) ^ n = ∑ p, B p z := by
    exact (sum_re_pow (fun x => Z z.1 x ^ 2 * conj (Z z.2 x ^ 2)) n).trans
      (Finset.sum_congr rfl fun p _ => congrArg Complex.re (word_cross (Z z.1) (Z z.2) p))
  dsimp only
  simp_rw [he, he']
  rw [integral_finsetSum _ (fun p _ => hG p), integral_finsetSum _ (fun p _ => hB p),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h := word_fourth (u := u) (v := v) hij hJ p
  simp only [mean_eq_integral] at h
  exact coefficient_le h.1 h.2 (replica_sq (μ := μ) ((hF p).pow 2)) t

/-- Comparing exponentials by all signed moments. The scalar field on the
first graph may be negative. -/
theorem exp_fourth_le [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (t : ℝ) :
    let H := exchange (N := N) u v J
    mean H (fun σ => Real.exp (t * ∑ x, fourth i j (σ x))) ≤
      mean H (fun σ => mean H (fun τ => Real.exp (256 * |t| * ∑ x, coupled i j (σ x) (τ x)))) := by
  let H := exchange (N := N) u v J
  let μ := graphLaw H
  have : IsProbabilityMeasure μ := graphLaw_probability (continuous_exchange u v J N)
  have hc := continuous_coupled_sum (I := I) i j
  have h := hasSum_le (moment_overlap (u := u) (v := v) hij hJ (t / 2))
    (exp_series μ ((continuous_fourth_sum i j).const_mul 2) (t / 2))
    (exp_series (μ.prod μ) (hc.const_mul 2) (256 * |t / 2|))
  have ha (s : ℝ) : t / 2 * (2 * s) = t * s := by ring
  have hb (s : ℝ) : 256 * |t / 2| * (2 * s) = 256 * |t| * s := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  simp only [ha, hb] at h
  rw [integral_prod _ ((hc.const_mul (256 * |t|)).rexp.integrable_of_hasCompactSupport
    (.of_compactSpace _))] at h
  simpa only [mean_eq_integral] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
