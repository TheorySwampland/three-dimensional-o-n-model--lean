module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Fejer
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Symbol
import Mathlib.MeasureTheory.Integral.Pi

/-! The quadratic form of a lattice kernel on a box is the integral of its
symbol against a product of three squared geometric sums. The mass of this
weight factors over the three directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open MeasureTheory Set Ward
open scoped ComplexConjugate

/-- The sites with nonnegative coordinates below the given lengths. -/
def box (n : Fin 3 → ℕ) : Finset Site :=
  Fintype.piFinset fun j => (Finset.range (n j)).map Nat.castEmbedding

theorem mem_box {n : Fin 3 → ℕ} {x : Site} : x ∈ box n ↔ ∀ j, 0 ≤ x j ∧ x j < n j := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
  refine forall_congr' fun j => ⟨?_, fun h => ⟨(x j).toNat, by omega, by omega⟩⟩
  rintro ⟨a, ha, he⟩
  omega

theorem card_box (n : Fin 3 → ℕ) : (box n).card = ∏ j, n j := by
  simp only [box, Fintype.card_piFinset, Finset.card_map, Finset.card_range]

/-- The squared modulus of the transform of a box. -/
def weight (n : Fin 3 → ℕ) (k : Momentum) : ℝ := ∏ j, mode (n j) (k j)

variable {n : Fin 3 → ℕ} {K : Site → ℝ} {G : Momentum → ℂ}

theorem weight_nonneg (n : Fin 3 → ℕ) (k : Momentum) : 0 ≤ weight n k :=
  Finset.prod_nonneg fun _ _ => mode_nonneg _ _

theorem continuous_weight (n : Fin 3 → ℕ) : Continuous (weight n) :=
  continuous_finsetProd _ fun j _ => (continuous_mode (n j)).comp (continuous_apply j)

theorem sum_wave (n : Fin 3 → ℕ) (k : Momentum) :
    ∑ x ∈ box n, wave x k = ∏ j, edge (n j) (k j) := by
  have h (x : Site) : wave x k = ∏ j, Complex.exp (Complex.I * (k j * (x j : ℝ) : ℝ)) := by
    rw [wave, ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]
  simp only [h, box]
  rw [← Finset.prod_univ_sum (fun j : Fin 3 => (Finset.range (n j)).map Nat.castEmbedding)
    fun j (a : ℤ) => Complex.exp (Complex.I * (k j * (a : ℝ) : ℝ))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.sum_map, edge]
  simp only [Nat.castEmbedding_apply, Int.cast_natCast]

theorem weight_eq (n : Fin 3 → ℕ) (k : Momentum) :
    (weight n k : ℂ) = ∑ x ∈ box n, ∑ y ∈ box n, wave (x - y) k := by
  have h : (weight n k : ℂ) = (∏ j, edge (n j) (k j)) * conj (∏ j, edge (n j) (k j)) := by
    rw [Complex.mul_conj', norm_prod, ← Complex.ofReal_pow, ← Finset.prod_pow]
    rfl
  rw [h, ← sum_wave, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [conj_wave, sub_eq_add_neg, wave_add]

theorem integrable_weight (hG : IntegrableOn G (cube 3)) (n : Fin 3 → ℕ) :
    IntegrableOn (fun k => (weight n k : ℂ) * G k) (cube 3) := by
  simp only [weight_eq, Finset.sum_mul]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => integrable_wave hG _

/-- The form of a kernel on a box in terms of its symbol. -/
theorem integral_weight (h : Reads K G) (n : Fin 3 → ℕ) :
    ∫ k in cube 3, (weight n k : ℂ) * G k =
      (((2 * Real.pi) ^ 3 * ∑ x ∈ box n, ∑ y ∈ box n, K (x - y) : ℝ) : ℂ) := by
  simp only [weight_eq, Finset.sum_mul]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => integrable_wave h.1 _]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => integrable_wave h.1 _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => h.2 _

theorem integral_weight_re (h : Reads K G) (n : Fin 3 → ℕ) :
    ∫ k in cube 3, weight n k * (G k).re =
      (2 * Real.pi) ^ 3 * ∑ x ∈ box n, ∑ y ∈ box n, K (x - y) := by
  have hr := congrArg Complex.re (integral_weight h n)
  rw [Complex.ofReal_re, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_weight h.1 n)] at hr
  simpa only [Complex.reCLM_apply, Complex.re_ofReal_mul] using hr

/-- Integrals of products over the cube factor. -/
theorem integral_product (f : Fin 3 → ℝ → ℝ) :
    ∫ k in cube 3, ∏ j, f j (k j) = ∏ j, ∫ t in Icc (-Real.pi) Real.pi, f j t := by
  rw [cube, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

/-- The total mass of the weight. -/
theorem integral_weight_one (n : Fin 3 → ℕ) :
    ∫ k in cube 3, weight n k = ∏ j, (2 * Real.pi * n j) := by
  unfold weight
  rw [integral_product fun j => mode (n j)]
  exact Finset.prod_congr rfl fun j _ => integral_mode (n j)

/-- The mass of the weight in a slab perpendicular to one direction. -/
theorem integral_slab (n : Fin 3 → ℕ) (i : Fin 3) {B : Set ℝ} {c : ℝ}
    (hc : ∫ t in Icc (-Real.pi) Real.pi, B.indicator (mode (n i)) t ≤ c) :
    ∫ k in cube 3, weight n k * B.indicator 1 (k i) ≤
      c * ∏ j ∈ Finset.univ.erase i, (2 * Real.pi * n j) := by
  classical
  let f (j : Fin 3) : ℝ → ℝ := if j = i then B.indicator (mode (n j)) else mode (n j)
  have he (k : Momentum) : weight n k * B.indicator 1 (k i) = ∏ j, f j (k j) := by
    rw [weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => f j (k j)) (Finset.mem_univ i), mul_right_comm]
    congr 1
    · simp only [f, ite_true]
      by_cases h : k i ∈ B
      · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, mul_one]
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [f, ite_eq_right (Finset.ne_of_mem_erase hj)]
  simp only [he]
  rw [integral_product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, ∫ t in Icc (-Real.pi) Real.pi, f j t =
      ∏ j ∈ Finset.univ.erase i, (2 * Real.pi * n j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [f, ite_eq_right (Finset.ne_of_mem_erase hj)]
    exact integral_mode (n j)
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => by positivity)
  simpa only [f, ite_true] using hc

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
