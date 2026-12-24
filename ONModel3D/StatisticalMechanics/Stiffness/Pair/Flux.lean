module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Cut
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
import Mathlib.Tactic.Linarith

/-! Sums of products of a potential with the quadrant derivatives of a rough
prediction. Near the faces of the box they are bounded by the weighted budget of
the derivatives and the Cauchy inequality, and far from the faces the derivatives
are negligible, continuity/scalar-variance/slice.md, section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (integral_mul_le sum_integral_mul_le)
open Cut (band extent inset IsWeight IsBudget)
open Mark (Axes)
open scoped ENNReal Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K : Site → SpinConfiguration N → ℝ} {D u : Site → SpinConfiguration N → ℝ} {c m : ℝ}
  {R M n P : ℕ} {Z : Finset Site}

/-- Derivatives with a weighted budget of the natural size. -/
structure IsFlux (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (K : Site → SpinConfiguration N → ℝ) (c : ℝ) (R : ℕ) (D : Site → SpinConfiguration N → ℝ) :
    Prop where
  memLp : ∀ x, MemLp (fun η => D x η / K x η) 2 (shade E ν).toMeasure
  sum : ∀ Z : Finset Site, ∑ x ∈ Z, ∫ η, (D x η / K x η) ^ 2 ∂(shade E ν).toMeasure ≤ c / (R:ℝ) ^ 2

/-- Derivatives which are negligible outside a band. -/
structure IsOff (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Set Site) (δ : ℝ)
    (D : Site → SpinConfiguration N → ℝ) : Prop where
  memLp : ∀ x ∉ B, MemLp (D x) 2 (shade E ν).toMeasure
  sum : ∀ Z : Finset Site, (∀ x ∈ Z, x ∉ B) →
    ∑ x ∈ Z, √(∫ η, D x η ^ 2 ∂(shade E ν).toMeasure) ≤ δ

theorem isFlux_of_budget {w : ℕ → Finset Site → ℝ} {ε C : ℝ} {F : ℕ → SpinConfiguration N → ℝ}
    {D : ℕ → Site → SpinConfiguration N → ℝ} (hK : IsWeight E ν K) (hC : 0 ≤ C) (hε : 0 < ε)
    (h : IsBudget β E ν K w ε C F D) : ∀ᶠ R in atTop, IsFlux E ν K (C / ε) R (D R) := by
  filter_upwards [h.gradient, h.budget, eventually_ge_atTop 1] with R h1 h2 hR
  have hc : 0 ≤ C / (ε * (R:ℝ) ^ 2) := by positivity
  obtain ⟨a, b⟩ := integrable_weighted h1.measurable_deriv hK h2 hc
  exact ⟨a, fun Z => (b Z).trans_eq (div_div _ _ _).symm⟩

theorem isOff_of_budget {w : ℕ → Finset Site → ℝ} {ε C : ℝ} {F : ℕ → SpinConfiguration N → ℝ}
    {D : ℕ → Site → SpinConfiguration N → ℝ} (h : IsBudget β E ν K w ε C F D) (P : ℕ) :
    ∀ᶠ R in atTop, IsOff E ν (band (extent R) (inset ε R)) ((R:ℝ) ^ (-(P:ℝ))) (D R) := by
  filter_upwards [h.gradient, h.outside P] with R h1 h2
  have hm := h1.measurable_deriv
  have hr : (0:ℝ) ≤ (R:ℝ) ^ (-(P:ℝ)) := by positivity
  have hi (x : Site) (hx : x ∉ band (extent R) (inset ε R)) : MemLp (D R x) 2 (shade E ν).toMeasure := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (hm x)]
    have h3 := ((_root_.le_tsum _ (⟨x, hx⟩ : ↥(band (extent R) (inset ε R))ᶜ)).trans h2).trans_lt
      ENNReal.ofReal_lt_top
    simp only at h3
    have h4 := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0:ℝ) < 1/2)).mp h3
    simpa using h4
  refine ⟨hi, fun Z hZ => ?_⟩
  have e (x : Site) (hx : x ∉ band (extent R) (inset ε R)) :
      ENNReal.ofReal √(∫ η, D R x η ^ 2 ∂(shade E ν).toMeasure) =
        (∫⁻ η, ‖D R x η‖ₑ ^ 2 ∂(shade E ν).toMeasure) ^ (1/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (by norm_num), ofReal_integral_eq_lintegral_ofReal (hi x hx).integrable_sq
        (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1
    refine lintegral_congr fun η => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_le_ofReal_iff hr, ENNReal.ofReal_sum_of_nonneg fun x _ => Real.sqrt_nonneg _,
    Finset.sum_congr rfl fun x hx => e x (hZ x hx)]
  refine le_trans ?_ h2
  let i : ↥Z ↪ ↥(band (extent R) (inset ε R))ᶜ := ⟨fun x => ⟨x.1, hZ x.1 x.2⟩, fun x y h =>
    Subtype.ext (congrArg (fun z : ↥(band (extent R) (inset ε R))ᶜ => z.val) h)⟩
  refine le_trans (le_of_eq ?_) (_root_.sum_le_tsum (Z.attach.map i))
  rw [Finset.sum_map]
  exact (Finset.sum_attach Z fun x =>
    (∫⁻ η, ‖D R x η‖ₑ ^ 2 ∂(shade E ν).toMeasure) ^ (1/2 : ℝ)).symm

/-- The Cauchy inequality with the budget. -/
theorem IsFlux.pair_le (hK : IsWeight E ν K) (h : IsFlux E ν K c R D) (hc : 0 ≤ c) (hR : 1 ≤ R)
    {A : ℝ} (hA : 0 ≤ A) (hu : ∀ x ∈ Z, MemLp (fun η => K x η * u x η) 2 (shade E ν).toMeasure)
    (hs : ∑ x ∈ Z, ∫ η, (K x η * u x η) ^ 2 ∂(shade E ν).toMeasure ≤ A * (R:ℝ) ^ 3) :
    (∀ x ∈ Z, Integrable (fun η => u x η * D x η) (shade E ν).toMeasure) ∧
      ∑ x ∈ Z, ∫ η, |u x η * D x η| ∂(shade E ν).toMeasure ≤ √(c * A) * (R:ℝ) ^ (1/2 : ℝ) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have e (x : Site) : (fun η => u x η * D x η) = fun η => (K x η * u x η) * (D x η / K x η) := by
    funext η
    have := (zero_lt_one.trans_le (hK.one_le x η)).ne'
    field_simp
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [e x]
    exact (hu x hx).integrable_mul (h.memLp x)
  · have h1 := sum_integral_mul_le Z hu (fun x _ => h.memLp x) hs (h.sum Z)
    have h2 (x : Site) : ∫ η, |u x η * D x η| ∂(shade E ν).toMeasure =
        ∫ η, |(K x η * u x η) * (D x η / K x η)| ∂(shade E ν).toMeasure :=
      congrArg (fun f : SpinConfiguration N → ℝ => ∫ η, |f η| ∂(shade E ν).toMeasure) (e x)
    simp only [h2]
    refine h1.trans (le_of_eq ?_)
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp

/-- The part away from the band. -/
theorem IsOff.pair_le {B : Set Site} {δ : ℝ} (h : IsOff E ν B δ D) (hm : 0 ≤ m)
    (hZ : ∀ x ∈ Z, x ∉ B) (hu : ∀ x ∈ Z, MemLp (u x) 2 (shade E ν).toMeasure)
    (hs : ∀ x ∈ Z, ∫ η, u x η ^ 2 ∂(shade E ν).toMeasure ≤ m ^ 2) :
    (∀ x ∈ Z, Integrable (fun η => u x η * D x η) (shade E ν).toMeasure) ∧
      ∑ x ∈ Z, ∫ η, |u x η * D x η| ∂(shade E ν).toMeasure ≤ m * δ := by
  refine ⟨fun x hx => (hu x hx).integrable_mul (h.memLp x (hZ x hx)), ?_⟩
  have h1 (x : Site) (hx : x ∈ Z) : ∫ η, |u x η * D x η| ∂(shade E ν).toMeasure ≤
      m * √(∫ η, D x η ^ 2 ∂(shade E ν).toMeasure) :=
    (integral_mul_le (hu x hx) (h.memLp x (hZ x hx))).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (hs x hx)).trans_eq (Real.sqrt_sq hm))
        (Real.sqrt_nonneg _))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sum Z hZ) hm

/-- The weight costs one fourth moment. -/
theorem weight_fourth (hK : IsWeight E ν K) (ht : IsTranslationInvariant ν) (x : Site)
    {v : SpinConfiguration N → ℝ} (hv : MemLp v 4 (shade E ν).toMeasure) :
    MemLp (fun η => K x η * v η) 2 (shade E ν).toMeasure ∧
      ∫ η, (K x η * v η) ^ 2 ∂(shade E ν).toMeasure ≤
        √(∫ η, K 0 η ^ 4 ∂(shade E ν).toMeasure) * √(∫ η, v η ^ 4 ∂(shade E ν).toMeasure) := by
  have hp (f : SpinConfiguration N → ℝ) (hf : AEStronglyMeasurable f (shade E ν).toMeasure)
      (hi : Integrable (fun η => f η ^ 4) (shade E ν).toMeasure) :
      MemLp (fun η => f η ^ 2) 2 (shade E ν).toMeasure := by
    refine (memLp_two_iff_integrable_sq (hf.pow 2)).mpr (hi.congr (ae_of_all _ fun η => ?_))
    simp only [Pi.pow_apply]
    ring
  have h1 := hp (K x) (hK.measurable x).aestronglyMeasurable (hK.integrable_pow ht x 4).1
  have h2 := hp v hv.aestronglyMeasurable (by
    have := hv.integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)
    refine this.congr (ae_of_all _ fun η => ?_)
    simp only [Real.norm_eq_abs, ← abs_pow]
    exact abs_of_nonneg (by positivity))
  have h3 := integral_mul_le h1 h2
  have e (f : SpinConfiguration N → ℝ) : ∫ η, (f η ^ 2) ^ 2 ∂(shade E ν).toMeasure =
      ∫ η, f η ^ 4 ∂(shade E ν).toMeasure := by simp only [← pow_mul]
  rw [e, e, (hK.integrable_pow ht x 4).2] at h3
  have h4 (η : SpinConfiguration N) : |K x η ^ 2 * v η ^ 2| = (K x η * v η) ^ 2 := by
    rw [← mul_pow, abs_of_nonneg (sq_nonneg _)]
  simp only [h4] at h3
  refine ⟨(memLp_two_iff_integrable_sq ((hK.measurable x).aestronglyMeasurable.mul
    hv.aestronglyMeasurable)).mpr ((h1.integrable_mul h2).congr (ae_of_all _ fun η => ?_)), h3⟩
  simp only [Pi.mul_apply, mul_pow]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
