module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Short
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Law
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign.Associate
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeVariation
import Mathlib.Tactic.Linarith

/-! The magnetic source of the transport identity. It is the magnetic window up to the
factor √2, and its conditional variance given the environment is of the order R⁻²,
continuity/stiffness.md, after (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade cover quench Disintegrates)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (sample Within)
open Cut (SignDecay Signs signLaw signCov lift natScale)
open Local (pairCovariance)
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {X Y : Spin N} {L R : ℕ} {g : RealTest}

/-- The coordinate difference of the two colours at a site. -/
def tilted (E : Axes N) (y : Site) (σ : SpinConfiguration N) : ℝ := ⟪E.q - E.p, (σ y).val⟫_ℝ

/-- The magnetic source of the transport identity. -/
def tally (E : Axes N) (L R : ℕ) (g : RealTest) (σ : SpinConfiguration N) : ℝ :=
  (∑ y ∈ box (L * R), sample R g y * tilted E y σ) / (R:ℝ) ^ (5/2 : ℝ)

theorem continuous_tilted (E : Axes N) (y : Site) : Continuous (tilted E y) :=
  continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply y))

theorem abs_tilted_le (E : Axes N) (y : Site) (σ : SpinConfiguration N) : |tilted E y σ| ≤ 2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 : ‖(σ y).val‖ = 1 := mem_sphere_zero_iff_norm.mp (σ y).property
  rw [h1, mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [E.norm_p, E.norm_q]
  norm_num

theorem continuous_tally (E : Axes N) (L R : ℕ) (g : RealTest) : Continuous (tally E L R g) :=
  (continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_tilted E y)).div_const _

/-- The source is the magnetic window up to a factor. -/
theorem tally_eq (hE : IsFrame E X Y) (hY : ⟪Y.val, magnetization ν⟫_ℝ = 0) (hg : Within L g)
    (hR : 1 ≤ R) (σ : SpinConfiguration N) : tally E L R g σ = √2 * window ν Y g R σ := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have h2 : (√2)⁻¹ + (√2)⁻¹ = √2 := by
    have h3 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have h1 : E.q - E.p = √2 • Y.val := by
    have h3 : (√2)⁻¹ • (X.val + Y.val) - (√2)⁻¹ • (X.val - Y.val) = ((√2)⁻¹ + (√2)⁻¹) • Y.val := by
      module
    rw [hE.first, hE.second, h3, h2]
  rw [window, Joint.spinField_eq_sum (S := box (L * R)) _ _ (fun x hx => by
    by_contra hn
    exact hx (by rw [← Compact.sample_eq hR]; exact Compact.sample_zero hg hR hn))]
  rw [tally, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tilted, h1, real_inner_smul_left, Compact.sample_eq hR, inner_sub_right, hY, sub_zero,
    Compact.natScale_val hR, neg_div, Real.rpow_neg hR0.le]
  ring

/-- The covariance of two finite sums at a fixed environment. -/
theorem signCov_sum (s : Finset Site) (c : Site → ℝ) {f : Site → Signs → ℝ} (hf : ∀ y, Continuous (f y))
    (η : SpinConfiguration N) :
    signCov β E η (fun ω => ∑ y ∈ s, c y * f y ω) (fun ω => ∑ y ∈ s, c y * f y ω) =
      ∑ y ∈ s, ∑ z ∈ s, c y * c z * signCov β E η (f y) (f z) := by
  have i1 (y : Site) : Integrable (fun ω => c y * f y ω) (signLaw β E η) :=
    Cut.integrable_signs (continuous_const.mul (hf y)) η
  have i2 (y z : Site) : Integrable (fun ω => c y * c z * (f y ω * f z ω)) (signLaw β E η) :=
    Cut.integrable_signs (continuous_const.mul ((hf y).mul (hf z))) η
  have e1 : ∫ ω, (∑ y ∈ s, c y * f y ω) * ∑ y ∈ s, c y * f y ω ∂signLaw β E η =
      ∑ y ∈ s, ∑ z ∈ s, c y * c z * ∫ ω, f y ω * f z ω ∂signLaw β E η := by
    have e2 (ω : Signs) : (∑ y ∈ s, c y * f y ω) * ∑ y ∈ s, c y * f y ω =
        ∑ y ∈ s, ∑ z ∈ s, c y * c z * (f y ω * f z ω) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    simp only [e2]
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => i2 y z]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun z _ => i2 y z]
    simp only [integral_const_mul]
  rw [signCov, e1, integral_finsetSum _ fun y _ => i1 y, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [signCov, integral_const_mul, integral_const_mul]
  ring

/-- The conditional variance of the source is of the order R⁻². -/
theorem exists_tally_variance (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν) (hd : Disintegrates β 0 E ν)
    (hs : SignDecay β E ν) (L : ℕ) (hg : ∀ x, |g x| ≤ 1) : ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℕ, 1 ≤ R →
      ∫ σ, (tally E L R g σ - quench β 0 E (tally E L R g) σ) ^ 2 ∂ν.toMeasure ≤ c / (R:ℝ) ^ 2 := by
  obtain ⟨K, hK, hc⟩ := exists_covariance_weight hβ hs
  let κ := ∫ η, K 0 η ^ 1 ∂(shade E ν).toMeasure
  have hκ : 0 ≤ κ := integral_nonneg fun η => pow_nonneg (zero_le_one.trans (hK.one_le 0 η)) 1
  refine ⟨12 * (2 * L + 1) ^ 3 * κ, by positivity, fun R hR => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  let W := tally E L R g
  let Q := quench β 0 E W
  have hW : Continuous W := continuous_tally E L R g
  obtain ⟨B, hB⟩ := Color.exists_bound hW
  have hQm : Measurable Q := Color.measurable_quench hβ 0 E hW
  have hQb := Color.abs_quench_le β 0 E hB
  have hint {f : SpinConfiguration N → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ σ, |f σ| ≤ b) :
      Integrable f ν.toMeasure := (integrable_const b).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  have hsq {f h : SpinConfiguration N → ℝ} (hf : ∀ σ, |f σ| ≤ B) (hh : ∀ σ, |h σ| ≤ B)
      (σ : SpinConfiguration N) : |f σ * h σ| ≤ B * B := by
    rw [abs_mul]
    exact mul_le_mul (hf σ) (hh σ) (abs_nonneg _) ((abs_nonneg _).trans (hf σ))
  have hWW : Continuous fun σ => W σ * W σ := hW.mul hW
  have i1 : Integrable (fun σ => W σ * W σ) ν.toMeasure :=
    hint (hW.measurable.mul hW.measurable) (hsq hB hB)
  have i2 : Integrable (fun σ => W σ * Q σ) ν.toMeasure :=
    hint (hW.measurable.mul hQm) (hsq hB hQb)
  have i3 : Integrable (fun σ => Q σ * Q σ) ν.toMeasure := hint (hQm.mul hQm) (hsq hQb hQb)
  have e1 := Decouple.integral_mul_env hβ hd hW.measurable hB hQm hQb (Color.quench_cover β 0 E W)
  have e2 := hd _ hWW
  have i4 : Integrable (quench β 0 E fun σ => W σ * W σ) ν.toMeasure :=
    Color.integrable_quench hβ 0 E hWW
  have e3 : ∫ σ, (W σ - Q σ) ^ 2 ∂ν.toMeasure =
      ∫ σ, (quench β 0 E (fun σ => W σ * W σ) σ - Q σ * Q σ) ∂ν.toMeasure := by
    have e4 (σ : SpinConfiguration N) : (W σ - Q σ) ^ 2 = W σ * W σ - 2 * (W σ * Q σ) + Q σ * Q σ := by ring
    have i5 : Integrable (fun σ => W σ * W σ - 2 * (W σ * Q σ)) ν.toMeasure := i1.sub (i2.const_mul 2)
    simp only [e4]
    rw [integral_add i5 i3, integral_sub i1 (i2.const_mul 2), integral_const_mul,
      e1, integral_sub i4 i3, ← e2]
    ring
  let c (y : Site) := sample R g y / (R:ℝ) ^ (5/2 : ℝ)
  have hWs (σ : SpinConfiguration N) : W σ = ∑ y ∈ box (L * R), c y * tilted E y σ := by
    simp only [W, tally, c, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hR5 : (R:ℝ) ^ (5/2 : ℝ) * (R:ℝ) ^ (5/2 : ℝ) = (R:ℝ) ^ 5 := by
    rw [← Real.rpow_add hR0]
    norm_num
  have hcc (y z : Site) : |c y * c z| ≤ ((R:ℝ) ^ 5)⁻¹ := by
    rw [div_mul_div_comm, hR5, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (R:ℝ) ^ 5),
      div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity)
      ((mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans (hg _))
  have hcov (σ : SpinConfiguration N) : quench β 0 E (fun σ => W σ * W σ) σ - Q σ * Q σ ≤
      ((R:ℝ) ^ 5)⁻¹ * (4 * ∑ y ∈ box (L * R), ∑ z ∈ box (L * R), pairCovariance β 0 E σ y z) := by
    have e4 : quench β 0 E (fun σ => W σ * W σ) σ - Q σ * Q σ =
        signCov β E σ (lift E W σ) (lift E W σ) := by
      simp only [Q]
      rw [Cut.quench_eq hWW, Cut.quench_eq hW]
      rfl
    have e5 : lift E W σ = fun ω => ∑ y ∈ box (L * R), c y * lift E (tilted E y) σ ω :=
      funext fun ω => hWs _
    rw [e4, e5, signCov_sum _ _ fun y => Cut.continuous_lift_right (continuous_tilted E y) σ,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hr (y : Site) : Cut.ReadsSigns (lift E (tilted E y) σ) {y} := by
      refine Cut.readsSigns_lift (fun σ τ h => ?_) σ
      simp only [tilted, h y (by simp)]
    have h1 := Cut.Sign.abs_signCov_le (E := E) (η := σ) hβ (hr y) (fun ω => abs_tilted_le E y _) (hr z)
      fun ω => abs_tilted_le E z _
    simp only [Finset.sum_singleton] at h1
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul (hcc y z) h1 (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hp := preserves_cover E ν
  have iK (y : Site) : Integrable (fun σ => K y (cover E σ) ^ 1) ν.toMeasure :=
    hp.integrable_comp_of_integrable (hK.integrable_pow ht y 1).1
  have eK (y : Site) : ∫ σ, K y (cover E σ) ^ 1 ∂ν.toMeasure = κ := by
    refine Eq.trans ?_ (hK.integrable_pow ht y 1).2
    rw [Color.integral_shade E ν (G := fun η => K y η ^ 1)
      ((hK.measurable y).pow_const 1).aestronglyMeasurable]
  rw [show (fun σ => (tally E L R g σ - quench β 0 E (tally E L R g) σ) ^ 2) =
    fun σ => (W σ - Q σ) ^ 2 from rfl, e3]
  have iS := (integrable_finsetSum (box (L * R)) fun y _ => (iK y).const_mul 3).const_mul
    (((R:ℝ) ^ 5)⁻¹ * 4)
  refine (integral_mono_ae (i4.sub i3) iS ?_).trans ?_
  · filter_upwards [Compact.ae_cover hc] with σ hσ
    refine (hcov σ).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    have h1 := hσ y (box (L * R))
    simp only [Cut.Sign.pairCovariance_cover] at h1
    rwa [pow_one]
  · rw [integral_const_mul, integral_finsetSum _ fun y _ => (iK y).const_mul 3]
    simp only [integral_const_mul, eK]
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right (Cut.card_macro_le L hR) (by positivity : 0 ≤ 3 * κ)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((R:ℝ) ^ 5)⁻¹ * 4)).trans (le_of_eq ?_)
    field_simp
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
