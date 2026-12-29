module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Weight
import UniqueCFT.Entropy.Inner.Parameter

/-! Measurability and mass control for a signed angular test.
Integrating the complete profile with the unit weight recovers the
straight charge, including both reflected halves. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Profile

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M B : ℝ} {f : ℝ → ℝ}

private theorem positive (hs : StripEntropy S M) (t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π/2)) :
    0 ≤ Inner.fullProfile S (exp t) θ :=
  mul_nonneg zero_le_two (UniqueCFT.Selection.WingMotion.charge_nonneg hs (exp_pos t)
    ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩)

theorem integrable (hs : StripEntropy S M) (hf : Measurable f)
    (hb : ∀ θ ∈ Ioo (0:ℝ) (π/2), |f θ| ≤ B) (t : ℝ) :
    IntegrableOn (fun θ => f θ * Inner.fullProfile S (exp t) θ) (Ioo 0 (π/2)) :=
  (Probe.Straight.Side.Sector.fullProfile_integrable hs t).bdd_mul hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => by rw [Real.norm_eq_abs]; exact hb θ hθ)

theorem nonneg (hs : StripEntropy S M) (hn : ∀ θ ∈ Ioo (0:ℝ) (π/2), 0 ≤ f θ) (t : ℝ) :
    0 ≤ signal S f t :=
  setIntegral_nonneg measurableSet_Ioo fun θ hθ => mul_nonneg (hn θ hθ) (positive hs t hθ)

theorem upper (hs : StripEntropy S M) (hr : Inner.FlipInvariant S) (_hf : Measurable f)
    (hb : ∀ θ ∈ Ioo (0:ℝ) (π/2), |f θ| ≤ B) (t : ℝ) :
    |signal S f t| ≤ B * straightLog S t := by
  have hi := (Probe.Straight.Side.Sector.fullProfile_integrable hs t).const_mul B
  rw [signal,straightLog,← Inner.fullProfile_mass hs hr (exp_pos _),
    ← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (positive hs t hθ)]
  exact mul_le_mul_of_nonneg_right (hb θ hθ) (positive hs t hθ)

theorem measurable (hs : StripEntropy S M) {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable (fun x => signal S (f x) (t x)) := by
  have hm : Measurable (fun p : Ω × ℝ => f p.1 p.2 * Inner.fullProfile S (exp (t p.1)) p.2) :=
    hf.mul ((Inner.measurable_fullCharge_params hs
      (measurable_exp.comp (ht.comp measurable_fst)) measurable_snd).const_mul 2)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Profile
