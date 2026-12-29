module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Front
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! On each ray the active radii fill a single segment. Bound the integral on
a fixed rectangle and use the polar area formula and Fubini there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Incidence (Profile region)

variable {H p q t u y b N l : ℝ}

private theorem polar_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = ray p.2 p.1 := by
  rw [Complex.polarCoord_symm_apply]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
    sub_zero,zero_add,add_zero,ray_re,ray_im]

theorem continuous_ray : Continuous (fun p : ℝ × ℝ => ray p.2 p.1) :=
  Complex.continuous_ofReal.comp continuous_fst |>.mul
    ((Complex.continuous_ofReal.comp (continuous_cos.comp continuous_snd)).add
      ((Complex.continuous_ofReal.comp (continuous_sin.comp continuous_snd)).mul
        (continuous_const (y := Complex.I))))
    |>.congr (fun p => by rw [← polar_eq, Complex.polarCoord_symm_apply]; rfl)

theorem jacobian {A : Set ℂ} {L C : ℝ} {R : ℝ → ℝ} {g : ℂ → ℝ}
    (hp : 0 < p) (hq : q ≤ π/2) (hL : 0 < L)
    (hR : ∀ t ∈ Ico p q, R t ≤ L)
    (ha : MeasurableSet A)
    (h : ∀ l : ℝ, 0 < l → ∀ t ∈ Ioo (-π) π,
      ray t l ∈ A ↔ t ∈ Ico p q ∧ l < R t)
    (hg : Measurable g) (hC : ∀ z, |g z| ≤ C) :
    (∫ z in A, g z) = ∫ t in Ioo p q, ∫ l in Ioo 0 (R t), l * g (ray t l) := by
  let G (w : ℝ × ℝ) := w.1 * A.indicator g (ray w.2 w.1)
  have htop : Ico p q ⊆ Ioo (-π) π := fun _ ht =>
    ⟨((neg_lt_zero.mpr pi_pos).trans hp).trans_le ht.1,
      ht.2.trans_le (hq.trans (half_le_self pi_pos.le))⟩
  have hi : IntegrableOn G (Ioo 0 L ×ˢ Ico p q) (volume.prod volume) := by
    rw [IntegrableOn,← Measure.prod_restrict]
    refine Integrable.of_bound (measurable_fst.mul
      ((hg.indicator ha).comp continuous_ray.measurable)).aestronglyMeasurable (L*C) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with w hw
    have hm : |A.indicator g (ray w.2 w.1)| ≤ C := by
      by_cases hx : ray w.2 w.1 ∈ A
      · rw [indicator_of_mem hx]; exact hC _
      rw [indicator_of_notMem hx,abs_zero]
      exact (abs_nonneg _).trans (hC 0)
    unfold G
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hw.1]
    exact mul_le_mul hw.2.le hm (abs_nonneg _) hL.le
  have he : (∫ z in A, g z) = ∫ w in polarCoord.target, G w := by
    rw [← integral_indicator ha,← Complex.integral_comp_polarCoord_symm]
    simp only [polar_eq,smul_eq_mul,G]
  rw [he,show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo)
      (prod_mono (show Ioo (0:ℝ) L ⊆ Ioi 0 from fun _ hx => hx.1) htop)]
  · rw [Measure.volume_eq_prod,← setIntegral_prod_swap, setIntegral_prod _ (by
      rw [IntegrableOn,← Measure.prod_restrict] at hi ⊢
      exact hi.swap),integral_Ico_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht' := Ioo_subset_Ico_self ht
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo_right (hR _ ht'))]
    · refine setIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
      simp only [G,Prod.swap,indicator_of_mem ((h _ hl.1 _ (htop ht')).mpr ⟨ht',hl.2⟩)]
    · intro l hl
      have hn : ray t l ∉ A := fun hx => hl.2 ⟨hl.1.1,((h _ hl.1.1 _ (htop ht')).mp hx).2⟩
      simp only [G,Prod.swap,indicator_of_notMem hn,mul_zero]
  · intro w hw
    have hn : ray w.2 w.1 ∉ A := by
      intro hx
      obtain ⟨ht,hl⟩ := (h _ hw.1.1 _ hw.1.2).mp hx
      exact hw.2 ⟨⟨hw.1.1,hl.trans_le (hR _ ht)⟩,ht⟩
    exact mul_eq_zero_of_right _ (indicator_of_notMem hn _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path
end
