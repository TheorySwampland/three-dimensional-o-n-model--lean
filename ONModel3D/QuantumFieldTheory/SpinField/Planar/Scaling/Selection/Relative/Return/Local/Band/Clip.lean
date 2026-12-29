module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A square-integrable finite product is approximated by bounded Lipschitz
functions of its factors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Filter MeasureTheory
open scoped BigOperators NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι]

private def clamp (b x : ℝ) : ℝ := max (-b) (min b x)

private theorem clamp_lipschitz (b : ℝ) : LipschitzWith 1 (clamp b) :=
  (LipschitzWith.id.const_min b).const_max (-b)

private theorem clamp_norm_le (b x : ℝ) (hb : 0 ≤ b) :
    ‖clamp b x‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg x]) (neg_abs_le x)),
    max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans (le_abs_self x))⟩

private theorem clamp_bounded (b x : ℝ) (hb : 0 ≤ b) :
    ‖clamp b x‖ ≤ b := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private def clippedProduct (b : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  ∏ i ∈ s, clamp b (x i)

private theorem clippedProduct_lipschitz (b : ℝ≥0) (s : Finset ι) :
    ∃ C : ℝ≥0, LipschitzWith C (clippedProduct b s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, LipschitzWith.of_dist_le_mul fun x y => by simp [clippedProduct]⟩
  | @insert i s hi ih =>
    obtain ⟨C, hC⟩ := ih
    have hclip : LipschitzWith 1 (fun x : ι → ℝ => clamp b (x i)) := by
      simpa only [one_mul, Function.comp_def] using
        (clamp_lipschitz b).comp (LipschitzWith.eval (α := fun _ : ι => ℝ) i)
    have hb (x : ι → ℝ) : ‖clippedProduct b s x‖ ≤ (b : ℝ) ^ s.card := by
      rw [clippedProduct, norm_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun _ _ => clamp_bounded _ _ b.property)
    refine ⟨b * C + b ^ s.card, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [clippedProduct, Finset.prod_insert hi, dist_eq_norm, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_pow]
    change ‖clamp b (x i) * clippedProduct b s x - clamp b (y i) * clippedProduct b s y‖ ≤ _
    have hdiff :
        clamp b (x i) * clippedProduct b s x - clamp b (y i) * clippedProduct b s y =
          clamp b (x i) * (clippedProduct b s x - clippedProduct b s y) +
            (clamp b (x i) - clamp b (y i)) * clippedProduct b s y := by ring
    have hcoord := hclip.norm_sub_le x y
    simp only [NNReal.coe_one, one_mul] at hcoord
    rw [hdiff, add_mul]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    exact add_le_add
      ((mul_le_mul (clamp_bounded _ _ b.property) (hC.norm_sub_le x y)
        (norm_nonneg _) b.property).trans_eq (mul_assoc _ _ _).symm)
      ((mul_le_mul hcoord (hb y) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- A finite product in (L^2) can be approximated by a Lipschitz function of
the factors, which need only be measurable individually. -/
theorem clip_product (X : ι → Ω → ℝ) (hx : ∀ i, Measurable (X i))
    (h : MemLp (fun ω => ∏ i, X i ω) 2 μ) {ε : ℝ} (he : 0 < ε) :
    ∃ (C : ℝ≥0) (g : (ι → ℝ) → ℝ), LipschitzWith C g ∧
      ∃ hg : MemLp (fun ω => g (fun i => X i ω)) 2 μ,
        ‖hg.toLp _ - h.toLp _‖ < ε := by
  let P (ω : Ω) : ℝ := ∏ i, X i ω
  let g (n : ℕ) := clippedProduct (n : ℝ) (Finset.univ : Finset ι)
  have hl (n : ℕ) : ∃ C : ℝ≥0, LipschitzWith C (g n) := by
    simpa [g] using clippedProduct_lipschitz (n : ℝ≥0) (Finset.univ : Finset ι)
  let G (n : ℕ) (ω : Ω) := g n (fun i => X i ω)
  have hbound (n : ℕ) (ω : Ω) : ‖G n ω‖ ≤ ‖P ω‖ := by
    simp only [G, g, clippedProduct, P, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => clamp_norm_le _ _ (Nat.cast_nonneg n))
  have hg (n : ℕ) : MemLp (G n) 2 μ :=
    h.of_le_mul (c := 1)
      (((hl n).choose_spec.continuous.measurable.comp (Measurable.of_eval hx)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by simpa only [one_mul] using hbound n ω)
  have heq (ω : Ω) : ∀ᶠ n in atTop, G n ω = P ω := by
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, |X i ω|)
    filter_upwards [eventually_ge_atTop N] with n hn
    apply Finset.prod_congr rfl
    intro i hi
    have hle : |X i ω| ≤ (n : ℝ) :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (X j ω)) hi).trans
        (hN.trans (Nat.cast_le.mpr hn))
    obtain ⟨ha, hb⟩ := abs_le.mp hle
    change clamp (n : ℝ) (X i ω) = X i ω
    rw [clamp, min_eq_right hb, max_eq_right ha]
  have hdiff (n : ℕ) (ω : Ω) : ‖G n ω - P ω‖ ≤ 2 * ‖P ω‖ := by
    calc
      _ ≤ ‖G n ω‖ + ‖P ω‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hbound n ω]
  have hint : Tendsto (fun n => ∫ ω, (G n ω - P ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence
        (F := fun n ω => (G n ω - P ω) ^ 2) (f := fun _ : Ω => (0 : ℝ))
        (fun ω => 4 * P ω ^ 2)
        (fun n => ((hg n).sub h).integrable_sq.aestronglyMeasurable)
        (h.integrable_sq.const_mul 4)
        (fun n => Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb := hdiff n ω
          simp only [Real.norm_eq_abs] at hb
          have hsq := mul_self_le_mul_self (abs_nonneg _) hb
          simpa only [← sq, sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq)
        (Eventually.of_forall fun ω => tendsto_const_nhds.congr' (by
          filter_upwards [heq ω] with n hn
          simp [hn])))
  have hnorm (n : ℕ) :
      ‖(hg n).toLp _ - h.toLp _‖ ^ 2 = ∫ ω, (G n ω - P ω) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hg n).toLp _) (h.toLp _),
      (hg n).coeFn_toLp, h.coeFn_toLp] with ω hd₀ hG hP
    simp only [hd₀, Pi.sub_apply, hG, hP, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, P]
  have hsmall := Metric.tendsto_nhds.mp hint (ε ^ 2) (pow_pos he _)
  obtain ⟨n, hn⟩ := hsmall.exists
  rw [← hnorm, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hn
  obtain ⟨C, hC⟩ := hl n
  exact ⟨C, g n, hC, hg n, by nlinarith [norm_nonneg ((hg n).toLp _ - h.toLp _)]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
