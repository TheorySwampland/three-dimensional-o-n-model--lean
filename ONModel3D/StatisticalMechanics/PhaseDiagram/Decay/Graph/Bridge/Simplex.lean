module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Dirichlet integrals with arbitrary positive parameters, reconnect/pin.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open ProbabilityTheory (beta beta_pos lintegral_betaPDF lintegral_betaPDF_eq_one)
open scoped ENNReal

theorem beta_unit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      ENNReal.ofReal (beta a b) := by
  have h := lintegral_betaPDF_eq_one ha hb
  have hc := beta_pos ha hb
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1)) := by fun_prop
  rw [lintegral_betaPDF] at h
  simp only [mul_assoc, ENNReal.ofReal_mul (one_div_pos.mpr hc).le] at h
  rw [lintegral_const_mul _ hm, one_div, ENNReal.ofReal_inv_of_pos hc] at h
  exact (ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h)).trans (inv_inv _)

/-- The beta integral on an interval of length `s`. -/
theorem beta_interval {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∫⁻ t in Ioo 0 s, ENNReal.ofReal (t ^ (a - 1) * (s - t) ^ (b - 1)) =
      ENNReal.ofReal (s ^ (a + b - 1) * beta a b) := by
  let φ : ℝ → ℝ≥0∞ := (Ioo 0 s).indicator fun t => ENNReal.ofReal (t ^ (a - 1) * (s - t) ^ (b - 1))
  have hφ : Measurable φ := by
    have h : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (a - 1) * (s - t) ^ (b - 1)) := by fun_prop
    exact h.indicator measurableSet_Ioo
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1)) := by fun_prop
  rw [← lintegral_indicator measurableSet_Ioo]
  change ∫⁻ t, φ t = _
  conv_lhs => rw [← Real.smul_map_volume_mul_left hs.ne']
  rw [lintegral_smul_measure, lintegral_map hφ (measurable_const_mul s), abs_of_pos hs, smul_eq_mul]
  have he (x : ℝ) : φ (s * x) = (Ioo 0 1).indicator (fun x => ENNReal.ofReal (s ^ (a + b - 2)) *
      ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1))) x := by
    have hx : s * x ∈ Ioo 0 s ↔ x ∈ Ioo 0 1 := by
      simp only [mem_Ioo, mul_pos_iff_of_pos_left hs, mul_lt_iff_lt_one_right hs]
    by_cases h : x ∈ Ioo 0 1
    · rw [indicator_of_mem h, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
      change (Ioo 0 s).indicator _ (s * x) = _
      rw [indicator_of_mem (hx.mpr h), show s - s * x = s * (1 - x) by ring,
        Real.mul_rpow hs.le h.1.le, Real.mul_rpow hs.le (sub_pos.mpr h.2).le,
        show a + b - 2 = (a - 1) + (b - 1) by ring, Real.rpow_add hs]
      congr 1
      ring
    · rw [indicator_of_notMem h]
      exact indicator_of_notMem (mt hx.mp h) _
  simp only [he]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hm, beta_unit ha hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← ENNReal.ofReal_mul hs.le, ← mul_assoc,
    show a + b - 1 = (a + b - 2) + 1 by ring, Real.rpow_add_one hs.ne', mul_comm s]

/-- The open simplex of positive times with total below `s`. -/
def simplex (k : ℕ) (s : ℝ) : Set (Fin k → ℝ) := {t | (∀ l, 0 < t l) ∧ ∑ l, t l < s}

theorem measurableSet_simplex (k : ℕ) (s : ℝ) : MeasurableSet (simplex k s) := by
  have h : simplex k s = (⋂ l, {t | 0 < t l}) ∩ {t | ∑ l, t l < s} := by
    ext t; simp [simplex]
  rw [h]
  exact (MeasurableSet.iInter fun l => measurableSet_lt measurable_const
    (measurable_pi_apply l)).inter (measurableSet_lt (Finset.measurable_fun_sum _ fun l _ =>
      measurable_pi_apply l) measurable_const)

/-- The Dirichlet weight with the parameters `a l` and `b`. -/
def weigh (k : ℕ) (a : Fin k → ℝ) (b s : ℝ) (t : Fin k → ℝ) : ℝ :=
  (∏ l, t l ^ (a l - 1)) * (s - ∑ l, t l) ^ (b - 1)

theorem measurable_weigh (k : ℕ) (a : Fin k → ℝ) (b s : ℝ) : Measurable (weigh k a b s) :=
  (Finset.measurable_fun_prod _ fun l _ => (measurable_pi_apply l).pow_const _).mul
    ((measurable_const.sub (Finset.measurable_fun_sum _ fun l _ =>
      measurable_pi_apply l)).pow_const _)

/-- The Dirichlet integral. -/
theorem simplex_integral (k : ℕ) {a : Fin k → ℝ} (ha : ∀ l, 0 < a l) {b s : ℝ} (hb : 0 < b)
    (hs : 0 < s) :
    ∫⁻ t, (simplex k s).indicator (fun t => ENNReal.ofReal (weigh k a b s t)) t =
      ENNReal.ofReal (s ^ (b - 1 + ∑ l, a l) *
        ((∏ l, Real.Gamma (a l)) * Real.Gamma b / Real.Gamma (b + ∑ l, a l))) := by
  induction k generalizing s with
  | zero =>
    have h : (fun t : Fin 0 → ℝ => (simplex 0 s).indicator
        (fun t => ENNReal.ofReal (weigh 0 a b s t)) t) = fun _ => ENNReal.ofReal (s ^ (b - 1)) := by
      funext t
      rw [indicator_of_mem (by simp [simplex, hs])]
      simp [weigh]
    rw [h, lintegral_const, volume_pi, Measure.pi_of_empty]
    simp [div_self (Real.Gamma_pos_of_pos hb).ne']
  | succ k ih =>
    set m := ∑ l, Fin.tail a l with hm
    have ht : ∀ l, 0 < Fin.tail a l := fun l => ha l.succ
    have hm₀ : 0 ≤ m := Finset.sum_nonneg fun l _ => (ht l).le
    have hsum : ∑ l, a l = a 0 + m := Fin.sum_univ_succ a
    let c := (∏ l, Real.Gamma (Fin.tail a l)) * Real.Gamma b / Real.Gamma (b + m)
    have hbm : 0 < b + m := by linarith
    have hc : 0 ≤ c := div_nonneg (mul_nonneg (Finset.prod_nonneg fun l _ =>
      (Real.Gamma_pos_of_pos (ht l)).le) (Real.Gamma_pos_of_pos hb).le)
        (Real.Gamma_pos_of_pos hbm).le
    have hmeas : Measurable fun t : Fin (k + 1) → ℝ => (simplex (k + 1) s).indicator
        (fun t => ENNReal.ofReal (weigh (k + 1) a b s t)) t :=
      (measurable_weigh _ a b s).ennreal_ofReal.indicator (measurableSet_simplex _ s)
    have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    rw [← hp.lintegral_comp hmeas, Measure.volume_eq_prod]
    refine (lintegral_prod _ (hmeas.comp hp.measurable).aemeasurable).trans ?_
    have hi (x : ℝ) : ∫⁻ t : Fin k → ℝ, (simplex (k + 1) s).indicator
        (fun t => ENNReal.ofReal (weigh (k + 1) a b s t))
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (x, t)) =
        (Ioo 0 s).indicator (fun x => ENNReal.ofReal c *
          ENNReal.ofReal (x ^ (a 0 - 1) * (s - x) ^ (b + m - 1))) x := by
      have hx (t : Fin k → ℝ) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
          (x, t) = (Fin.cons x t : Fin (k + 1) → ℝ) := Fin.insertNth_zero' x t
      have hmem (t : Fin k → ℝ) : (Fin.cons x t : Fin (k + 1) → ℝ) ∈ simplex (k + 1) s ↔
          0 < x ∧ t ∈ simplex k (s - x) := by
        simp only [simplex, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
          Fin.sum_univ_succ, lt_sub_iff_add_lt', and_assoc]
      by_cases h : x ∈ Ioo 0 s
      · have hx₀ := Real.rpow_nonneg h.1.le (a 0 - 1)
        rw [indicator_of_mem h, ← ENNReal.ofReal_mul hc, mul_left_comm, ENNReal.ofReal_mul hx₀,
          show b + m - 1 = b - 1 + m by ring, mul_comm c, ← ih ht (sub_pos.mpr h.2),
          ← lintegral_const_mul _ ((measurable_weigh _ _ b _).ennreal_ofReal.indicator
            (measurableSet_simplex _ _))]
        refine lintegral_congr fun t => ?_
        rw [hx]
        by_cases ht : t ∈ simplex k (s - x)
        · rw [indicator_of_mem ht, indicator_of_mem ((hmem t).mpr ⟨h.1, ht⟩),
            ← ENNReal.ofReal_mul hx₀]
          refine congrArg ENNReal.ofReal ?_
          simp only [weigh, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            Fin.tail, sub_sub, mul_assoc]
        · rw [indicator_of_notMem ht, indicator_of_notMem fun h' => ht ((hmem t).mp h').2, mul_zero]
      · rw [indicator_of_notMem h]
        refine (lintegral_congr fun t => ?_).trans lintegral_zero
        rw [hx]
        refine indicator_of_notMem (fun ht => h ⟨((hmem t).mp ht).1, ?_⟩) _
        have hq := ((hmem t).mp ht).2
        have : 0 ≤ ∑ l, t l := Finset.sum_nonneg fun l _ => (hq.1 l).le
        linarith [hq.2]
    have hmx : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (a 0 - 1) * (s - x) ^ (b + m - 1)) := by
      fun_prop
    refine (lintegral_congr hi).trans ?_
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hmx,
      beta_interval (ha 0) hbm hs, ← ENNReal.ofReal_mul hc, hsum, Fin.prod_univ_succ]
    refine congrArg ENNReal.ofReal ?_
    have hg := (Real.Gamma_pos_of_pos hbm).ne'
    have hn := (Real.Gamma_pos_of_pos (show 0 < a 0 + (b + m) by linarith [ha 0])).ne'
    rw [show a 0 + (b + m) - 1 = b - 1 + (a 0 + m) by ring,
      show b + (a 0 + m) = a 0 + (b + m) by ring, beta]
    change (∏ l, Real.Gamma (Fin.tail a l)) * Real.Gamma b / Real.Gamma (b + m) * _ =
      _ * (Real.Gamma (a 0) * (∏ l, Real.Gamma (Fin.tail a l)) * Real.Gamma b / _)
    field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
