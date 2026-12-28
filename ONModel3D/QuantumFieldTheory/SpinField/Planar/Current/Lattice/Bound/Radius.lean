module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Local

/-!
# Choosing a cube for every label from its nearest distance

A label is isolated when its distance to all others exceeds a multiple of
its support radius. Its cube then has a radius proportional to that
distance. Every other label is a bounded observation near one site. The
result keeps one power of the nearest distance for each label.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem power_le {t v α : ℝ} (hv : 0 < v) (h : v / 160 ≤ t) (hα : 0 ≤ α) :
    t ^ (-α) ≤ 160 ^ α * v ^ (-α) := by
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr hα)).trans_eq ?_
  rw [Real.div_rpow hv.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 160),
    div_inv_eq_mul, mul_comm]

/-- The product bound for observables with their own supports, powers and
amplitudes. A wide observable must be isolated. A narrow one may collide. -/
theorem word_bound (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {x : Fin m → Site} {X : Fin m → Observable}
      {k : Fin m → ℕ} {α A r : Fin m → ℝ} {a : Spacing},
      (∀ i, IsBoundedObservable (X i)) → (∀ i, DependsOn (X i) (box (k i) : Set Site)) →
      (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ A i) → (∀ i, 1 ≤ k i) → (∀ i, 0 ≤ r i) → (∀ i, r i ≤ 1) →
      (∀ i j, i ≠ j → r i ≤ a.val * dist (x i) (x j)) →
      (∀ i, ∀ q : ℕ, k i ≤ q → a.val * q ≤ 1 →
        prediction (X i) q ≤ A i * (a.val * q) ^ (-α i)) →
      (∀ i, 80 * a.val * k i ≤ r i ∨ k i = 1 ∧ ∀ σ, |X i σ| ≤ A i * a.val ^ (-α i)) →
      |Transfer.productWord ν X x| ≤
        C ^ m * ∏ i, (A i * 160 ^ α i * (a.val + r i) ^ (-α i)) := by
  obtain ⟨C, hC, hc⟩ := isolated_bound hν ht
  refine ⟨C, hC, ?_⟩
  intro m x X k α A r a hb hs hα hA hk hr hr' hd hp hn
  have ha : 0 < a.val := a.property
  let s := Finset.univ.filter fun i => 80 * a.val * k i ≤ r i
  let q := fun i => if i ∈ s then ⌊r i / (40 * a.val)⌋₊ else 1
  have hmem {i} : i ∈ s ↔ 80 * a.val * k i ≤ r i := by simp [s]
  have hq {i} (hi : i ∈ s) : (q i : ℝ) ≤ r i / (40 * a.val) := by
    simp only [q, hi, ite_true]
    exact Nat.floor_le (div_nonneg (hr i) (by positivity))
  have hq₁ {i} (hi : i ∈ s) : 2 * k i ≤ q i := by
    simp only [q, hi, ite_true]
    refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
    push_cast
    linarith only [hmem.mp hi]
  have hq₂ {i} (hi : i ∈ s) : r i / 80 ≤ a.val * q i := by
    have hf := Nat.lt_floor_add_one (r i / (40 * a.val))
    have hq' : r i / (40 * a.val) < (q i : ℝ) + 1 := by simpa only [q, hi, ite_true] using hf
    have hq₀ : 1 ≤ q i := by
      have := hq₁ hi
      have := hk i
      omega
    have hone : (1 : ℝ) ≤ q i := by exact_mod_cast hq₀
    rw [div_lt_iff₀ (by positivity)] at hq'
    nlinarith only [hq', hone, ha]
  have hq₃ {i} (hi : i ∈ s) : a.val * q i ≤ r i / 40 := by
    have := mul_le_mul_of_nonneg_left (hq hi) ha.le
    refine this.trans_eq ?_
    field_simp
  have hlarge {i} (hi : i ∈ s) : 80 * a.val ≤ r i := by
    have h₁ : (1 : ℝ) ≤ k i := by exact_mod_cast hk i
    nlinarith only [hmem.mp hi, h₁, ha]
  have hone {i} (hi : i ∉ s) : q i = 1 := by simp only [q, hi, ite_false]
  have hsmall {i} (hi : i ∉ s) := (hn i).resolve_left (fun h => hi (hmem.mpr h))
  have hiso : Isolated x q s := by
    intro i hi
    refine ⟨by have := hq₁ hi; have := hk i; omega, fun j hij => ?_⟩
    refine lt_of_mul_lt_mul_left ?_ ha.le
    have hdi := hd i j hij
    have hi' := hq₃ hi
    have hl := hlarge hi
    by_cases hj : j ∈ s
    · have hdj := hd j i hij.symm
      rw [dist_comm] at hdj
      nlinarith only [hdi, hdj, hi', hq₃ hj, hl, ha]
    rw [hone hj]
    push_cast
    nlinarith only [hdi, hi', hl, ha]
  have hsup (i) : DependsOn (X i) (box (q i) : Set Site) := by
    refine (hs i).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset ?_))
    by_cases hi : i ∈ s
    · have := hq₁ hi
      omega
    · exact (hsmall hi).1.le.trans_eq (hone hi).symm
  have hv (i) : 0 < a.val + r i := add_pos_of_pos_of_nonneg ha (hr i)
  have hE (i) {t : ℝ} (h : (a.val + r i) / 160 ≤ t) :
      A i * t ^ (-α i) ≤ A i * 160 ^ α i * (a.val + r i) ^ (-α i) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (power_le (hv i) h (hα i)) (hA i)
  refine hc hiso hb hsup (fun i => ?_) (fun i hi => ?_) (fun i hi σ => ?_)
  · have := hA i
    have := hv i
    positivity
  · have h₁ : k i ≤ q i := by
      have := hq₁ hi
      omega
    refine (hp i (q i) h₁ ((hq₃ hi).trans (by linarith only [hr' i]))).trans (hE i ?_)
    linarith only [hq₂ hi, hlarge hi, ha]
  · refine ((hsmall hi).2 σ).trans (hE i ?_)
    have hlt := lt_of_not_ge fun h => hi (hmem.mpr h)
    rw [(hsmall hi).1, Nat.cast_one, mul_one] at hlt
    linarith only [hlt, ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
