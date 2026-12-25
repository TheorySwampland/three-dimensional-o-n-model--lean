module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Tactic

/-! Integrals along one coordinate for the mass of the Newton kernel in a thin tube,
non-gaussianity/plateau/tube.md, (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass

open MeasureTheory Set
open scoped ENNReal

theorem interval_lintegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ u ∈ Icc a b, 0 ≤ f u) :
    ∫⁻ u in Icc a b, ENNReal.ofReal (f u) = ENNReal.ofReal (∫ u in a..b, f u) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall h0))]

/-- The logarithm of one side. -/
theorem side_le {δ l X c : ℝ} (hδ : 0 < δ) (hl : 0 ≤ l) :
    ∫⁻ u in Icc c (c + l) ∩ {u | X + δ ≤ u}, ENNReal.ofReal (|u - X|⁻¹) ≤
      ENNReal.ofReal (Real.log (1 + l / δ)) := by
  set s := max c (X + δ) with hs
  have hsX : δ ≤ s - X := by have := le_max_right c (X + δ); linarith
  have hsub : Icc c (c + l) ∩ {u | X + δ ≤ u} ⊆ Icc s (s + l) := fun u hu =>
    ⟨max_le hu.1.1 hu.2, hu.1.2.trans (by have := le_max_left c (X + δ); linarith)⟩
  refine (lintegral_mono_set hsub).trans ?_
  have hpos (u : ℝ) (hu : u ∈ Icc s (s + l)) : 0 < u - X := by linarith [hu.1]
  have h1 : ∫⁻ u in Icc s (s + l), ENNReal.ofReal (|u - X|⁻¹) =
      ∫⁻ u in Icc s (s + l), ENNReal.ofReal ((u - X)⁻¹) :=
    setLIntegral_congr_fun measurableSet_Icc fun u hu => by rw [abs_of_pos (hpos u hu)]
  rw [h1, interval_lintegral (f := fun u => (u - X)⁻¹) (by linarith) (ContinuousOn.inv₀ (by fun_prop)
    fun u hu => (hpos u hu).ne') fun u hu => (inv_pos.mpr (hpos u hu)).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ∫ u in s..(s + l), (u - X)⁻¹ = ∫ u in (s - X)..(s + l - X), u⁻¹ :=
    intervalIntegral.integral_comp_sub_right (fun u => u⁻¹) X
  rw [h2, integral_inv_of_pos (by linarith) (by linarith)]
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_iff₀ (by linarith)]
  have h3 : l ≤ l / δ * (s - X) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hsX hl
  linarith

/-- The inverse distance along the tube, outside a ball of its width. -/
theorem long_le {δ l X c : ℝ} (hδ : 0 < δ) (hl : 0 ≤ l) :
    ∫⁻ u in Icc c (c + l), (if δ ≤ |u - X| then ENNReal.ofReal (|u - X|⁻¹) else 0) ≤
      ENNReal.ofReal (2 * Real.log (1 + l / δ)) := by
  have hdiv : 0 ≤ l / δ := by positivity
  have hlog : 0 ≤ Real.log (1 + l / δ) := Real.log_nonneg (by linarith)
  have h1 := side_le (X := X) (c := c) hδ hl
  have h2 := side_le (X := -X) (c := -(c + l)) hδ hl
  have h3 : ∫⁻ u in Icc (-(c + l)) (-(c + l) + l) ∩ {u | -X + δ ≤ u}, ENNReal.ofReal (|u - -X|⁻¹) =
      ∫⁻ u in Icc c (c + l) ∩ {u | u ≤ X - δ}, ENNReal.ofReal (|u - X|⁻¹) := by
    have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u => ENNReal.ofReal (|u - X|⁻¹))
      (Icc c (c + l) ∩ {u | u ≤ X - δ})
    have he : (Neg.neg ⁻¹' (Icc c (c + l) ∩ {u | u ≤ X - δ}) : Set ℝ) =
        Icc (-(c + l)) (-(c + l) + l) ∩ {u | -X + δ ≤ u} := by
      ext u
      simp only [mem_preimage, mem_inter_iff, mem_Icc, mem_ofPred_eq]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    rw [he] at hp
    rw [← hp]
    refine lintegral_congr fun u => ?_
    rw [show -u - X = -(u - -X) by ring, abs_neg]
  rw [h3] at h2
  rw [two_mul, ENNReal.ofReal_add hlog hlog]
  refine le_trans ?_ (add_le_add h1 h2)
  have hS1 : MeasurableSet (Icc c (c + l) ∩ {u | X + δ ≤ u}) := measurableSet_Icc.inter measurableSet_Ici
  have hS2 : MeasurableSet (Icc c (c + l) ∩ {u | u ≤ X - δ}) := measurableSet_Icc.inter measurableSet_Iic
  rw [← lintegral_indicator hS1, ← lintegral_indicator hS2, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_add_left (Measurable.indicator (by fun_prop) hS1)]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ Icc c (c + l)
  · rw [indicator_of_mem hu]
    split_ifs with h
    · rcases le_abs.mp h with h | h
      · rw [indicator_of_mem (show u ∈ Icc c (c + l) ∩ {u | X + δ ≤ u} from ⟨hu, by
          change X + δ ≤ u; linarith⟩)]
        exact le_self_add
      · rw [indicator_of_mem (show u ∈ Icc c (c + l) ∩ {u | u ≤ X - δ} from ⟨hu, by
          change u ≤ X - δ; linarith⟩)]
        exact le_add_self
    · exact zero_le
  · rw [indicator_of_notMem hu]
    exact zero_le

theorem root_near {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ t in Icc 0 δ, ENNReal.ofReal |t| ^ (-(1 / 2) : ℝ) = ENNReal.ofReal (2 * √δ) := by
  have h1 : ∫⁻ t in Icc 0 δ, ENNReal.ofReal |t| ^ (-(1 / 2) : ℝ) =
      ∫⁻ t in Ioc 0 δ, ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) := by
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
    exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
      rw [abs_of_pos ht.1, ENNReal.ofReal_rpow_of_pos ht.1]
  have h2 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    hδ.le).mp h2) ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht =>
      Real.rpow_nonneg ht.1.le _)), ← intervalIntegral.integral_of_le hδ.le,
    integral_rpow (.inl (by norm_num))]
  congr 1
  rw [Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
  norm_num
  ring

/-- The inverse root across the tube. -/
theorem root_le {δ X c : ℝ} (hδ : 0 < δ) :
    ∫⁻ u in Icc c (c + δ), ENNReal.ofReal |u - X| ^ (-(1 / 2) : ℝ) ≤ ENNReal.ofReal (5 * √δ) := by
  let g (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal |t| ^ (-(1 / 2) : ℝ)
  have hg : Measurable g := by fun_prop
  have hs := Real.sqrt_pos.mpr hδ
  have h1 (u : ℝ) : g (u - X) ≤ (Icc 0 δ).indicator g (u - X) + (Icc 0 δ).indicator g (X - u) +
      ENNReal.ofReal (√δ)⁻¹ := by
    by_cases h : |u - X| ≤ δ
    · rcases le_total X u with h' | h'
      · rw [indicator_of_mem (show u - X ∈ Icc 0 δ from ⟨by linarith, (abs_le.mp h).2⟩), add_assoc]
        exact le_self_add
      · rw [indicator_of_mem (show X - u ∈ Icc 0 δ from ⟨by linarith, by linarith [(abs_le.mp h).1]⟩)]
        have : g (X - u) = g (u - X) := by simp only [g]; rw [abs_sub_comm]
        rw [this]
        exact le_add_right le_add_self
    · refine le_trans ?_ le_add_self
      have h2 : 0 < |u - X| := hδ.trans (not_le.mp h)
      simp only [g]
      rw [ENNReal.ofReal_rpow_of_pos h2]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg h2.le, Real.sqrt_eq_rpow]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hδ.le (not_le.mp h).le (by norm_num))
  have h2 : ∫⁻ u, (Icc 0 δ).indicator g (u - X) = ENNReal.ofReal (2 * √δ) := by
    rw [lintegral_sub_right_eq_self (fun t => (Icc 0 δ).indicator g t) X,
      lintegral_indicator measurableSet_Icc]
    exact root_near hδ
  have h3 : ∫⁻ u, (Icc 0 δ).indicator g (X - u) = ENNReal.ofReal (2 * √δ) := by
    rw [lintegral_sub_left_eq_self (fun t => (Icc 0 δ).indicator g t) X,
      lintegral_indicator measurableSet_Icc]
    exact root_near hδ
  have hi : Measurable ((Icc 0 δ).indicator g) := hg.indicator measurableSet_Icc
  have hi1 : Measurable fun u => (Icc 0 δ).indicator g (u - X) := hi.comp (measurable_id.sub_const X)
  calc _ ≤ ∫⁻ u in Icc c (c + δ), ((Icc 0 δ).indicator g (u - X) + (Icc 0 δ).indicator g (X - u) +
        ENNReal.ofReal (√δ)⁻¹) := lintegral_mono h1
    _ = (∫⁻ u in Icc c (c + δ), (Icc 0 δ).indicator g (u - X)) +
        (∫⁻ u in Icc c (c + δ), (Icc 0 δ).indicator g (X - u)) +
          ENNReal.ofReal (√δ)⁻¹ * ENNReal.ofReal δ := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left hi1,
          setLIntegral_const, Real.volume_Icc, add_sub_cancel_left]
    _ ≤ ENNReal.ofReal (2 * √δ) + ENNReal.ofReal (2 * √δ) + ENNReal.ofReal (√δ) := by
        refine add_le_add (add_le_add ((setLIntegral_le_lintegral _ _).trans_eq h2)
          ((setLIntegral_le_lintegral _ _).trans_eq h3)) (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have := Real.mul_self_sqrt hδ.le
        field_simp
        linarith
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass
end
