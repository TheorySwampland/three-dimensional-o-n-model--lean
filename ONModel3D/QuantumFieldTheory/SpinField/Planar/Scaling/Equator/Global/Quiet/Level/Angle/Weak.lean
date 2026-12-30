module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.ProductLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A uniform square bound on products is sufficient to pass a vanishing
pairing against any square-integrable endpoint to the limit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter MeasureTheory
open Rigid.Special.Axis.Margin
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem uniform_weight {f : ℕ → Ω → ℝ} {u : Ω → ℂ} {C : ℝ≥0∞}
    (hu : MemLp u 2 μ) (hc : C ≠ 0) (ht : C ≠ ⊤) (hb : ∀ n, eLpNorm (f n) 2 μ ≤ C) :
    UnifIntegrable (fun n => f n • u) 1 μ := by
  have hv := unifIntegrable_const (ι := ℕ) one_le_two (by norm_num) hu
  refine unifIntegrable_iff'.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := unifIntegrable_iff'.mp hv (ε/C) (ENNReal.div_pos hε.ne' ht)
  refine ⟨δ,hδ,fun n s hs hμ => ?_⟩
  have h := eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (r := 1) (φ := f n) (f := u)
    (μ := μ.restrict s) zero_lt_one
  exact h.trans ((mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (hb n))
    (hd n s hs hμ)).trans_eq (ENNReal.mul_div_cancel hc ht))

theorem weak_product {ι : Type*} [Fintype ι] {f : ℕ → ι → Ω → ℝ} {g : ι → Ω → ℝ}
    {u : Ω → ℂ} {R : ℝ} (hu : MemLp u 2 μ) (hm : ∀ n i, AEStronglyMeasurable (f n i) μ)
    (h : ∀ i, TendstoInMeasure μ (fun n => f n i) atTop (g i))
    (hb : ∀ n, Integrable (fun w => (∏ i, f n i w)^2) μ ∧ (∫ w, (∏ i, f n i w)^2 ∂μ) ≤ R)
    (hz : ∀ᶠ n in atTop, (∫ w, star (u w) * ((∏ i, f n i w : ℝ) : ℂ) ∂μ) = 0) :
    (∫ w, star (u w) * ((∏ i, g i w : ℝ) : ℂ) ∂μ) = 0 := by
  let F (n : ℕ) (w : Ω) := ∏ i, f n i w
  let G (w : Ω) := ∏ i, g i w
  let C := ENNReal.ofReal (max 1 (R ^ ((2:ℝ)⁻¹)))
  have hC : C ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))).ne'
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    rw [show F n = ∏ i, f n i from funext fun w => (Finset.prod_apply w _ _).symm]
    exact Finset.aestronglyMeasurable_prod _ fun i _ => hm n i
  have h₂ (n : ℕ) : MemLp (F n) 2 μ := (memLp_two_iff_integrable_sq (hF n)).mpr (hb n).1
  have hB (n : ℕ) : eLpNorm (F n) 2 μ ≤ C := by
    rw [(h₂ n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (integral_nonneg fun w => sq_nonneg (F n w))
      (hb n).2 (by positivity : 0 ≤ (2:ℝ)⁻¹)).trans (le_max_right _ _))
  obtain ⟨b,hb',ha⟩ := PlaneWord.extract h (Finset.univ : Finset ι)
  have ht : ∀ᵐ w ∂μ, Tendsto (fun n => F (b n) w) atTop (𝓝 (G w)) := by
    filter_upwards [ha] with w hw
    exact tendsto_finsetProd _ fun i hi => hw i hi
  have hG := aestronglyMeasurable_of_tendsto_ae atTop (fun n => hF (b n)) ht
  have hg : MemLp G 2 μ := memLp_iff.mpr ((Lp.eLpNorm_le_of_ae_tendsto
    (.of_forall fun n => hB (b n)) (fun n => hF (b n)) hG ht).trans_lt ENNReal.ofReal_lt_top)
  have hi (n) : MemLp (F (b n) • star u) 1 μ := (h₂ _).smul hu.star
  have hg' : MemLp (G • star u) 1 μ := hg.smul hu.star
  have hlim := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hi n).aestronglyMeasurable) hg'
    (uniform_weight hu.star hC ENNReal.ofReal_ne_top (fun n => hB (b n)))
    (ht.mono fun w hw => hw.smul_const (star (u w)))
  have he (q : Ω → ℝ) : (q • star u) = fun w => star (u w) * (q w : ℂ) :=
    funext fun w => (show q w • star (u w) = (q w : ℂ) * star (u w) from Complex.real_smul).trans
      (mul_comm _ _)
  have hlim' := tendsto_integral_of_L1' _ (.of_forall fun n => (hi n).integrable le_rfl) hlim
  simp_rw [he] at hlim'
  exact tendsto_nhds_unique hlim'
    (tendsto_const_nhds.congr' ((hb'.tendsto_atTop.eventually hz).mono fun _ h => h.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
