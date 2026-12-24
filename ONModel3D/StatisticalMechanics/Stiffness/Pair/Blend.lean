module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Slope
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Chain
import Mathlib.Tactic.Linarith

/-! The actual rotation of an averaged prediction along a macroscopic wave, paired
with a reading with a bounded fourth moment, is close to a constant times the mean
of the reading, continuity/scalar-variance/slice.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Within sample)
open Cut (extent inset predict rough live sum_live sum_live_one ne_zero_of_live IsMixture)
open Decouple (HasRotation total)
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {X Y : Spin N} {F : ℕ → SpinConfiguration N → ℝ} {ℓ : RealTest → ℝ}
  {w : ℝ → ℕ → Finset Site → ℝ} {C₀ : ℝ}

theorem compact_of_within {M : ℕ} {f : RealTest} (h : Within M f) : HasCompactSupport (⇑f) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (M:ℝ)) fun x hx => h x ?_
  by_contra hn
  simp only [not_exists, not_lt] at hn
  exact hx (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).mpr hn))

/-- The slope of the averaged prediction is the average of the slopes. -/
theorem total_eq {H : SpinConfiguration N → ℝ} {V : Site → SpinConfiguration N → ℝ} {b : RealTest}
    {M R n : ℕ} {u : Finset Site → ℝ} (hV : HasRotation E (rough β ν n u H) V) (hb : Within M b)
    (hR : 1 ≤ R) {Z : Finset Site → SpinConfiguration N → ℝ}
    (hZ : ∀ S ∈ live n u, ∀ᵐ σ ∂ν.toMeasure,
      HasDerivAt (fun t => predict β ν S H (wave E b R t σ)) (Z S σ) 0) :
    ∀ᵐ σ ∂ν.toMeasure, total M R b V σ = ∑ S ∈ live n u, u S * Z S σ := by
  filter_upwards [(ae_ball_iff (live n u).countable_toSet).mpr hZ] with σ hσ
  refine (hasDerivAt_wave hV hb hR σ).unique ?_
  have h1 : (fun t => rough β ν n u H (wave E b R t σ)) =
      fun t => ∑ S ∈ live n u, u S * predict β ν S H (wave E b R t σ) :=
    funext fun t => sum_live n u fun S => predict β ν S H (wave E b R t σ)
  rw [h1]
  exact HasDerivAt.fun_sum fun S hS => (hσ S hS).const_mul (u S)

/-- The elementary bound of a product by a small first moment. -/
theorem product_small {s : ℝ} (hs : 0 < s) (z y : ℝ) :
    |z * y| ≤ (2 * s)⁻¹ * |z| + s / 4 * (z ^ 2 + y ^ 4) := by
  have h1 : |y| ≤ (2 * s)⁻¹ + s / 2 * y ^ 2 := by
    have h2 : (2 * s)⁻¹ + s / 2 * y ^ 2 - |y| = (1 - s * |y|) ^ 2 / (2 * s) := by
      rw [← sq_abs y]
      field_simp
      ring
    have h3 : 0 ≤ (1 - s * |y|) ^ 2 / (2 * s) := by positivity
    linarith
  rw [abs_mul]
  have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg z)
  have h5 : |z| * y ^ 2 ≤ (z ^ 2 + y ^ 4) / 2 := by
    rw [← sq_abs z]
    nlinarith [sq_nonneg (|z| - y ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ s / 2)]

theorem integral_product_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z Ψ : Ω → ℝ} (hZ : Measurable Z) (hZ2 : Integrable (fun σ => Z σ ^ 2) μ)
    (hΨ : Measurable Ψ) (hb : ∃ c, ∀ σ, |Ψ σ| ≤ c) {s a A B : ℝ} (hs : 0 < s)
    (h1 : ∫ σ, |Z σ| ∂μ ≤ a * s ^ 2) (h2 : ∫ σ, Z σ ^ 2 ∂μ ≤ A) (h3 : ∫ σ, Ψ σ ^ 4 ∂μ ≤ B) :
    Integrable (fun σ => Z σ * Ψ σ) μ ∧ ∫ σ, |Z σ * Ψ σ| ∂μ ≤ s * (a / 2 + (A + B) / 4) := by
  obtain ⟨c, hc⟩ := hb
  have hm : MemLp Z 2 μ := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mpr hZ2
  have i1 : Integrable Z μ := hm.integrable one_le_two
  have i2 : Integrable (fun σ => Ψ σ ^ 4) μ := by
    refine (integrable_const (c ^ 4)).mono' (hΨ.pow_const 4).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc σ) 4
  have i3 : Integrable (fun σ => Z σ * Ψ σ) μ := by
    have := i1.bdd_mul (c := c) hΨ.aestronglyMeasurable (ae_of_all _ hc)
    simpa only [mul_comm] using this
  refine ⟨i3, ?_⟩
  have i4 := (i1.abs.const_mul (2 * s)⁻¹).add ((hZ2.add i2).const_mul (s / 4))
  refine (integral_mono i3.abs i4 fun σ => product_small hs (Z σ) (Ψ σ)).trans ?_
  rw [integral_add' (i1.abs.const_mul _) ((hZ2.add i2).const_mul _), integral_const_mul,
    integral_const_mul, integral_add' hZ2 i2]
  have h4 : (2 * s)⁻¹ * ∫ σ, |Z σ| ∂μ ≤ s * (a / 2) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    ring
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity : 0 ≤ s / 4)
  linarith

/-- The pairing of the rotation of the averaged prediction with a reading. -/
theorem exists_pairing (hβ : 0 < β) (hν : IsPhase β ν) (hE : IsFrame E X Y) (hr : Rigid E ν F ℓ)
    (hF : ∃ K, ∀ᶠ R in atTop, ∫ σ, F R σ ^ 4 ∂ν.toMeasure ≤ K)
    (hl : ∀ᶠ R in atTop, DependsOn (F R) {x | x 0 < 0})
    (hw : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (w ε R))
    (hc : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, ∀ S, w ε R S ≠ 0 →
      ∫ σ, (predict β ν S (F R) σ - plane ν (F R) σ) ^ 2 ∂ν.toMeasure ≤ C₀ * ε)
    {M : ℕ} {b : RealTest} (hb : Within M b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0:ℝ) (1/4),
      ∀ᶠ R in atTop, ∀ V, HasRotation E (rough β ν (extent R) (w ε R) (F R)) V →
        ∀ Ψ : SpinConfiguration N → ℝ, Measurable Ψ → (∃ c, ∀ σ, |Ψ σ| ≤ c) → ∀ B : ℝ,
          ∫ σ, Ψ σ ^ 4 ∂ν.toMeasure ≤ B →
            |∫ σ, total M R b V σ * Ψ σ ∂ν.toMeasure - ℓ b * ∫ σ, Ψ σ ∂ν.toMeasure| ≤
              (C + B) * ε ^ (1/8 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_isSlope hβ hν hE hr hF hl hw hc (compact_of_within hb)
  refine ⟨C, hC, fun ε hε => ?_⟩
  have hε0 := hε.1
  let s := ε ^ (1/8 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hε0 _
  have hs2 : ε ^ (1/4 : ℝ) = s ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    norm_num
  filter_upwards [h ε hε, hw ε hε, eventually_ge_atTop 1] with R h1 h2 hR V hV Ψ hΨ hΨb B hB
  have hB0 : 0 ≤ B := (integral_nonneg fun σ => by positivity).trans hB
  let L := live (extent R) (w ε R)
  choose! Z hZ using h1
  have hZ' (S : Finset Site) (hS : S ∈ L) := hZ S (ne_zero_of_live hS)
  have he := total_eq (Z := Z) hV hb hR fun S hS => (hZ' S hS).deriv
  have hsum : ∑ S ∈ L, w ε R S = 1 := sum_live_one h2
  have hone (S : Finset Site) (hS : S ∈ L) := integral_product_small (a := C) (A := C)
    ((hZ' S hS).measurable.sub_const (ℓ b)) (hZ' S hS).square hΨ hΨb hs
      ((hZ' S hS).mean.trans_eq (by rw [hs2])) (hZ' S hS).second hB
  have hΨi : Integrable Ψ ν.toMeasure := by
    obtain ⟨c, hc⟩ := hΨb
    exact (integrable_const c).mono' hΨ.aestronglyMeasurable (ae_of_all _ hc)
  have e1 : ∫ σ, total M R b V σ * Ψ σ ∂ν.toMeasure =
      ∫ σ, (∑ S ∈ L, w ε R S * ((Z S σ - ℓ b) * Ψ σ) + ℓ b * Ψ σ) ∂ν.toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [he] with σ hσ
    have h3 : ∑ S ∈ L, w ε R S * ((Z S σ - ℓ b) * Ψ σ) =
        (∑ S ∈ L, w ε R S * Z S σ - (∑ S ∈ L, w ε R S) * ℓ b) * Ψ σ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [h3, hsum, hσ]
    ring
  have i1 := fun S (hS : S ∈ L) => (hone S hS).1.const_mul (w ε R S)
  rw [e1, integral_add (integrable_finsetSum _ i1) (hΨi.const_mul _), integral_const_mul,
    add_sub_cancel_right, integral_finsetSum _ i1]
  simp only [integral_const_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h4 (S : Finset Site) (hS : S ∈ L) : |w ε R S * ∫ σ, (Z S σ - ℓ b) * Ψ σ ∂ν.toMeasure| ≤
      w ε R S * (s * (C / 2 + (C + B) / 4)) := by
    rw [abs_mul, abs_of_nonneg (h2.nonneg S)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (hone S hS).2) (h2.nonneg S)
  refine (Finset.sum_le_sum h4).trans ?_
  rw [← Finset.sum_mul, hsum, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hs.le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
