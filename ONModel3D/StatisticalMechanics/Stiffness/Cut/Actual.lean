module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Budget
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! From weighted square sums to averages of order 3/2 without a weight,
continuity/scalar-variance/average.md, section 2, and the square sum of the
derivatives of the averaged prediction under rotations of the actual spins,
continuity/scalar-variance/slice.md, (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open Mark (Axes)
open scoped Topology ENNReal

variable {N : ℕ+} {CD : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : SpinConfiguration N → ℝ} {S : Finset Site} {x : Site} {M n R : ℕ}
  {w : Finset Site → ℝ} {D : Site → SpinConfiguration N → ℝ}
  {Δ : Finset Site → Site → SpinConfiguration N → ℝ}

theorem rpow_mul_le {t k : ℝ} (ht : 0 ≤ t) (hk : 1 ≤ k) : (t * k) ^ (3/2 : ℝ) ≤ t ^ 2 + k ^ 6 := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have h1 : ((t * k) ^ (3/2 : ℝ)) ^ 2 = t ^ 3 * k ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg ht hk0),
      show (3/2 : ℝ) * ((2:ℕ) : ℝ) = ((3:ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h1]
  by_cases h : t ≤ k ^ 3
  · have h2 : t ^ 3 * k ^ 3 ≤ (k ^ 3) ^ 3 * k ^ 3 := by gcongr
    have h3 : 0 ≤ t ^ 4 + 2 * t ^ 2 * k ^ 6 := by positivity
    linarith only [h2, h3, show (t ^ 2 + k ^ 6) ^ 2 = t ^ 4 + 2 * t ^ 2 * k ^ 6 + (k ^ 3) ^ 3 * k ^ 3 by ring]
  · have h2 : t ^ 3 * k ^ 3 ≤ t ^ 3 * t := by gcongr; exact (not_le.mp h).le
    have h3 : 0 ≤ 2 * t ^ 2 * k ^ 6 + k ^ 12 := by positivity
    linarith only [h2, h3, show (t ^ 2 + k ^ 6) ^ 2 = t ^ 3 * t + (2 * t ^ 2 * k ^ 6 + k ^ 12) by ring]

/-- A weighted square sum of the natural size bounds the average of order 3/2. -/
theorem average_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f k : Site → X → ℝ} {c κ : ℝ} (hR : 1 ≤ R) (Z : Finset Site)
    (hk : ∀ x η, 1 ≤ k x η) (hf : ∀ x ∈ Z, Integrable (fun η => (f x η / k x η) ^ 2) μ)
    (hκ : ∀ x, Integrable (fun η => k x η ^ 6) μ) (hκ' : ∀ x, ∫ η, k x η ^ 6 ∂μ ≤ κ)
    (h : ∑ x ∈ Z, ∫ η, (f x η / k x η) ^ 2 ∂μ ≤ c / R ^ 2) :
    ∑ x ∈ Z, ∫ η, ((R:ℝ) ^ (5/2 : ℝ) * |f x η|) ^ (3/2 : ℝ) ∂μ ≤ c * R ^ 3 + Z.card * κ := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have h5 : ((R:ℝ) ^ (5/2 : ℝ)) ^ 2 = (R:ℝ) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le,
      show (5/2 : ℝ) * ((2:ℕ) : ℝ) = ((5:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 (x : Site) (hx : x ∈ Z) : ∫ η, ((R:ℝ) ^ (5/2 : ℝ) * |f x η|) ^ (3/2 : ℝ) ∂μ ≤
      (R:ℝ) ^ 5 * ∫ η, (f x η / k x η) ^ 2 ∂μ + κ := by
    have h2 (η : X) : ((R:ℝ) ^ (5/2 : ℝ) * |f x η|) ^ (3/2 : ℝ) ≤
        (R:ℝ) ^ 5 * (f x η / k x η) ^ 2 + k x η ^ 6 := by
      have hk0 : 0 < k x η := one_pos.trans_le (hk x η)
      have h3 := rpow_mul_le (t := (R:ℝ) ^ (5/2 : ℝ) * |f x η| / k x η)
        (div_nonneg (mul_nonneg (Real.rpow_nonneg hR0.le _) (abs_nonneg _)) hk0.le) (hk x η)
      rw [div_mul_cancel₀ _ hk0.ne'] at h3
      refine h3.trans_eq ?_
      rw [div_pow, mul_pow, h5, sq_abs, div_pow, mul_div_assoc]
    refine (integral_mono_of_nonneg (ae_of_all _ fun η => Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg hR0.le _) (abs_nonneg _)) _)
        (((hf x hx).const_mul _).add (hκ x)) (ae_of_all _ h2)).trans ?_
    rw [integral_add' ((hf x hx).const_mul _) (hκ x), integral_const_mul]
    exact add_le_add le_rfl (hκ' x)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_) le_rfl
  field_simp

/-- The number of sites of a macroscopic box. -/
theorem card_macro_le (m : ℕ) (hR : 1 ≤ R) :
    ((box (m * R)).card : ℝ) ≤ (2 * m + 1) ^ 3 * (R:ℝ) ^ 3 := by
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  rw [card_box, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  push_cast
  linarith only [h1]

/-- The rotation of one spin costs at most the increment of the cube around it. -/
theorem IsLoose.sqrt_le (h : IsLoose ν CD S F D) (hF : Continuous F) (hCD : 0 ≤ CD) (x : Site) :
    √(∫ σ, D x σ ^ 2 ∂ν.toMeasure) ≤ √CD * incr (fun T => gain ν F T) S x (2 * 2 ^ 0) := by
  by_cases hx : x ∈ frontier S
  · have hn : IsNear S x (2 * 2 ^ 0) := ⟨x, hx, self_mem_cell x _⟩
    rw [incr, ite_eq_left hn, ← Real.sqrt_mul hCD]
    refine Real.sqrt_le_sqrt ((h.bound x).trans (mul_le_mul_of_nonneg_left ?_ hCD))
    have e1 := gain_mono (ν := ν) hF (Finset.coe_subset.mpr (Finset.union_subset_union
      (subset_refl S) (cell_mono x (by norm_num : 1 ≤ 2 * 2 ^ 0))))
    have e2 := gain_mono (ν := ν) hF (Finset.coe_subset.mpr
      (Finset.sdiff_subset (s := S) (t := cell x (2 * 2 ^ 0))))
    change _ ≤ gain ν F _ - gain ν F _
    linarith only [e1, e2]
  · simp only [h.zero x hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, Real.sqrt_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (incr_nonneg _ _ _ _)

/-- The square norm of the averaged derivative at one site. -/
theorem IsSetting.integral_blend_sq_le (h : IsSetting ν CD M n w F Δ) (hCD : 0 ≤ CD) (x : Site) :
    ∫ σ, blend M w Δ x σ ^ 2 ∂ν.toMeasure ≤
      CD * jump M w (fun T => gain ν F T) x (2 * 2 ^ 0) ^ 2 := by
  have hm {D : SpinConfiguration N → ℝ} (hD : Continuous D) : MemLp D 2 ν.toMeasure :=
    hD.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hf := Fits.sum (μ := ν.toMeasure) (s := live M w) fun S hS =>
    (show Fits ν.toMeasure (Δ S x) (√CD * incr (fun T => gain ν F T) S x (2 * 2 ^ 0)) from
      let hl := h.loose S (h.live_subset hS)
      ⟨(hm (hl.continuous x)).aestronglyMeasurable, mul_nonneg (Real.sqrt_nonneg _)
        (incr_nonneg _ _ _ _), (eLpNorm_two (hm (hl.continuous x))).trans_le
          (ENNReal.ofReal_le_ofReal (hl.sqrt_le h.continuous hCD x))⟩).const_mul (w S)
  have e1 : (fun σ => ∑ S ∈ live M w, w S * Δ S x σ) = blend M w Δ x :=
    funext fun σ => (sum_live M w fun S => Δ S x σ).symm
  have e2 : ∑ S ∈ live M w, |w S| * (√CD * incr (fun T => gain ν F T) S x (2 * 2 ^ 0)) =
      √CD * jump M w (fun T => gain ν F T) x (2 * 2 ^ 0) := by
    have e3 : jump M w (fun T => gain ν F T) x (2 * 2 ^ 0) =
        ∑ S ∈ live M w, w S * incr (fun T => gain ν F T) S x (2 * 2 ^ 0) :=
      sum_live M w fun S => incr (fun T => gain ν F T) S x (2 * 2 ^ 0)
    rw [e3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [abs_of_nonneg (h.mixture.nonneg S)]; ring
  rw [e1, e2] at hf
  have hc : Continuous (blend M w Δ x) := by
    rw [← e1]
    exact continuous_finsetSum _ fun S hS => continuous_const.mul
      ((h.loose S (h.live_subset hS)).continuous x)
  have h1 := hf.sq_lintegral_le
  have h2 : ∫⁻ σ, ‖blend M w Δ x σ‖ₑ ^ 2 ∂ν.toMeasure =
      ENNReal.ofReal (∫ σ, blend M w Δ x σ ^ 2 ∂ν.toMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hm hc).integrable_sq (ae_of_all _ fun σ => sq_nonneg _)]
    refine lintegral_congr fun σ => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h2, mul_pow, Real.sq_sqrt hCD] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCD (sq_nonneg _))).mp h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
