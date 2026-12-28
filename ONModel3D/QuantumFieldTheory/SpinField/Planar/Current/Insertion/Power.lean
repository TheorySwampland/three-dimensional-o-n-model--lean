module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Potential

/-! A fixed power of an ordered product is again controlled by an ordered
product. Every exponent is multiplied by the same number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation MeasureTheory
open Stress.Geometry Stress.Insertion
open scoped ENNReal

variable {n : ℕ} {q Δ : ℝ} {g g' k k' : Point 2 → ℝ≥0∞} {c : ℝ≥0∞}

/-- The combinatorial factor for one row. -/
def rowFactor (q : ℝ) (n : ℕ) : ℝ≥0∞ := 2 ^ (q - 1) * (1 + (n : ℝ≥0∞) ^ (q - 1))

theorem rowFactor_ne_top (hq : 1 ≤ q) (n : ℕ) : rowFactor q n ≠ ⊤ := by
  have h := sub_nonneg.mpr hq
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h ENNReal.ofNat_ne_top)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.rpow_ne_top_of_nonneg h (ENNReal.natCast_ne_top n)⟩)

private theorem row_power (hq : 1 ≤ q) (s : Finset (Fin n)) (A : ℝ≥0∞)
    (t : Fin n → ℝ≥0∞) :
    (A + ∑ j ∈ s, t j) ^ q ≤ rowFactor q n * (A ^ q + ∑ j ∈ s, t j ^ q) := by
  have h := sub_nonneg.mpr hq
  have hc : (s.card : ℝ≥0∞) ≤ n := by
    exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  calc
    _ ≤ 2 ^ (q - 1) * (A ^ q + (∑ j ∈ s, t j) ^ q) :=
      ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
    _ ≤ 2 ^ (q - 1) * (A ^ q + (n : ℝ≥0∞) ^ (q - 1) * ∑ j ∈ s, t j ^ q) := by
      gcongr
      exact (ENNReal.rpow_sum_le_const_mul_sum_rpow s t hq).trans
        (mul_le_mul_left (ENNReal.rpow_le_rpow hc h) _)
    _ ≤ 2 ^ (q - 1) * ((1 + (n : ℝ≥0∞) ^ (q - 1)) * (A ^ q + ∑ j ∈ s, t j ^ q)) := by
      refine mul_le_mul_right ?_ _
      rw [mul_add, add_mul, add_mul, one_mul, one_mul]
      exact add_le_add le_self_add le_add_self
    _ = _ := by rw [rowFactor, mul_assoc]

/-- Pass from a power of the two weights to the corresponding product. -/
theorem chain_power (hq : 1 ≤ q) (hg : ∀ z, g z ^ q ≤ c * g' z)
    (hk : ∀ z, k z ^ q ≤ c * k' z) (y : Config 2 n) :
    chain g k y ^ q ≤ (rowFactor q n * c) ^ n * chain g' k' y := by
  unfold chain
  rw [← ENNReal.prod_rpow_of_nonneg (zero_le_one.trans hq)]
  calc
    _ ≤ ∏ i : Fin n, (rowFactor q n * c) *
        (g' (y i) + ∑ j ∈ Finset.univ.filter (i < ·), k' (y i - y j)) := by
      refine Finset.prod_le_prod fun i _ => (row_power hq _ _ _).trans ?_
      rw [mul_assoc, mul_add c, Finset.mul_sum]
      gcongr with j _
      · exact hg _
      · exact hk _
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The ordered magnetic weight, including all infinite values at collisions. -/
theorem ordered_le_chain (hΔ : 0 < Δ) (x : Point 2) (y : Config 2 n) :
    ENNReal.ofReal (orderedWeight Δ x y) ≤
      chain (fun z => 1 + pole Δ (z - x)) (pole (2 * Δ)) y := by
  have hr (p : Point 2) (a : ℝ) : 0 ≤ radius p ^ a := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hs (i : Fin n) : 0 ≤ ∑ j ∈ Finset.univ.filter (i < ·), radius (y i - y j) ^ (-2 * Δ) :=
    Finset.sum_nonneg fun _ _ => hr _ _
  unfold orderedWeight chain
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ =>
    add_nonneg (add_nonneg zero_le_one (hr _ _)) (hs i)]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [ENNReal.ofReal_add (add_nonneg zero_le_one (hr _ _)) (hs i),
    ENNReal.ofReal_add zero_le_one (hr _ _), ENNReal.ofReal_one,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => hr _ _]
  refine add_le_add (add_le_add le_rfl (ofReal_le_pole hΔ _))
    (Finset.sum_le_sum fun j _ => ?_)
  rw [neg_mul]
  exact ofReal_le_pole (by positivity) _

/-- The power used in the local norm changes only the exponents. -/
theorem ordered_power (hΔ : 0 < Δ) (hq : 1 ≤ q) (x : Point 2) (y : Config 2 n) :
    ENNReal.ofReal (orderedWeight Δ x y) ^ q ≤ (rowFactor q n * 2 ^ (q - 1)) ^ n *
      chain (fun z => 1 + pole (q * Δ) (z - x)) (pole (q * (2 * Δ))) y := by
  refine (ENNReal.rpow_le_rpow (ordered_le_chain hΔ x y) (zero_le_one.trans hq)).trans
    (chain_power hq (fun z => ?_) (fun z => ?_) y)
  · refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq).trans_eq ?_
    rw [ENNReal.one_rpow, pole_rpow]
  · rw [pole_rpow]
    refine le_mul_of_one_le_left zero_le ?_
    simpa using ENNReal.rpow_le_rpow (one_le_two (α := ℝ≥0∞)) (sub_nonneg.mpr hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
