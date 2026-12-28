module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Risk
import Mathlib.Tactic.NormNum

/-! Average the predictor on one coordinate while leaving the target and
the other observations intact. Its mean squared error increases by at
most four times the integrated density error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Joint)

variable {Ω I : Type} {A D : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → I} {K F : Ω × Ω → ℝ} {Y : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem diagonal {C : ℝ} (h : Joint μ A D K) (hf : Measurable[A.prod D] F)
    (hc : 0 < C) (hv : ∀ q, F q ∈ Set.Icc 0 C) :
    (∫ x, F (x,x) ∂μ) = ∫ q, K q * F q ∂μ.prod μ := by
  have he := h.test (fun q => F q / C) (hf.div_const C)
    (fun q => ⟨div_nonneg (hv q).1 hc.le,(div_le_one hc).mpr (hv q).2⟩)
  simp only [← mul_div_assoc,integral_div] at he
  exact (div_left_inj₀ hc.ne').mp he

theorem shifted {C : ℝ} (hu : Measurable u) (hk : Integrable K (μ.prod μ))
    (hf : Measurable F) (hv : ∀ q, |F q| ≤ C) :
    (∫ q, K q * project μ u F q ∂μ.prod μ) ≤
      (∫ q, K q * F q ∂μ.prod μ) + C * ∫ q, |K q - project μ u K q| ∂μ.prod μ := by
  have ha := (hf.aestronglyMeasurable (μ := μ.prod μ))
  have hb : ∀ᵐ q ∂μ.prod μ, ‖F q‖ ≤ C :=
    .of_forall fun q => (Real.norm_eq_abs _).trans_le (hv q)
  have hi := integrable_project hu hk
  have hs : Integrable (fun q => C * |K q - project μ u K q|) (μ.prod μ) :=
    (hk.sub hi).abs.const_mul _
  rw [integral_project_swap hu hk hf hv,← integral_const_mul,
    ← integral_add (hk.mul_bdd ha hb) hs]
  refine integral_mono (hi.mul_bdd ha hb) ((hk.mul_bdd ha hb).add hs) fun q => ?_
  change project μ u K q * F q ≤ K q * F q + C * |K q - project μ u K q|
  rw [add_comm,← sub_le_iff_le_add,← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_sub_comm,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hv q) (abs_nonneg _)

theorem square_le (ha : A ≤ m) (hd : D ≤ m) (hu : Measurable[A] u)
    (hk : Joint μ A D K) (hy : Measurable[D] Y) (hY : ∀ x, |Y x| ≤ 1)
    (hf : Measurable[A.prod D] F) (hF : ∀ q, |F q| ≤ 1) :
    (∫ x, (Y x - project μ u F (x,x))^2 ∂μ) ≤
      (∫ x, (Y x - F (x,x))^2 ∂μ) + 4 * ∫ q, |K q - project μ u K q| ∂μ.prod μ := by
  let R (H : Ω × Ω → ℝ) (q : Ω × Ω) := (Y q.2 - H q)^2
  have hm {H} (h : Measurable[A.prod D] H) : Measurable[A.prod D] (R H) :=
    ((hy.comp measurable_snd).sub h).pow_const 2
  have hv {H} (h : ∀ q, |H q| ≤ 1) (q : Ω × Ω) : |R H q| ≤ 4 :=
    Refresh.square_bound (hY _) (h q)
  have he {H} (h : Measurable[A.prod D] H) (hb : ∀ q, |H q| ≤ 1) :
      (∫ x, (Y x - H (x,x))^2 ∂μ) = ∫ q, K q * R H q ∂μ.prod μ :=
    diagonal hk (hm h) (show (0:ℝ) < 4 by norm_num)
      (fun q => ⟨sq_nonneg _,(le_abs_self _).trans (hv hb q)⟩)
  have h₀ := MeasurableSpace.prod_mono ha hd
  have ht := (hm hf).mono h₀ le_rfl
  have hp := (measurable_project (u := u) μ ha hf).mono
    (MeasurableSpace.prod_mono hu.comap_le le_rfl) le_rfl
  have hm' := hu.mono ha le_rfl
  rw [he hp (abs_project μ u hF),he hf hF]
  refine le_trans ?_ (shifted hm' hk.integrable ht (hv hF))
  have hi : Integrable (R F) (μ.prod μ) :=
    Integrable.of_bound ht.aestronglyMeasurable 4
      (.of_forall fun q => (Real.norm_eq_abs _).trans_le (hv hF q))
  refine integral_mono_of_nonneg (.of_forall fun q => mul_nonneg (hk.nonneg q) (sq_nonneg _))
    (hk.integrable.mul_bdd (integrable_project hm' hi).aestronglyMeasurable
      (.of_forall fun q => (Real.norm_eq_abs _).trans_le (abs_project μ u (hv hF) q))) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cell_nonzero μ u)] with q hq
  exact mul_le_mul_of_nonneg_left (square_project μ u Y (hf.mono h₀ le_rfl) hF q
    (ENNReal.toReal_pos hq (measure_ne_top _ _))) (hk.nonneg q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
