module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Product
import Mathlib.Tactic.Abel

/-! A common set of enlarged magnetic configurations. All initial
widths used in the finite dyadic recurrence have the same separating
gap to the exterior, and every one of them increases the progress variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Geometry

open Filter Set
open scoped Classical

variable {S b α a t : ℝ}

/-- Choose a single dyadic enlargement for all the initial samples.
The original configuration is reached exactly after `n` contractions. -/
theorem dyadic {m : ℕ} (hS : 1 < S) (hb : 0 < b) (hm : 2^(m+1) ≤ S ^ b) :
    ∃ n : ℕ, m < n ∧ ∀ j ≤ m, (2 : ℝ)^(n-j) ∈ Icc (S ^ (2*b)) (S ^ (3*b)) := by
  have hp := zero_lt_one.trans hS
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
    (Real.one_le_rpow hS.le (show 0 ≤ 2*b by positivity)) one_lt_two
  refine ⟨k + (m+1), by omega, fun j hj => ⟨?_, ?_⟩⟩
  · exact hk'.le.trans (pow_le_pow_right₀ one_le_two (by omega))
  · refine (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)).trans ?_
    rw [pow_add, show 3*b = 2*b + b by ring, Real.rpow_add hp]
    exact mul_le_mul hk hm (by positivity) (by positivity)

variable {J X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : J → X} {A : Finset J} {i : J}

/-- Dilation about an actual member of the isolated cluster. -/
def enlarge (x : J → X) (A : Finset J) (i : J) (t : ℝ) (j : J) : X :=
  if j ∈ A then x i + t • (x j - x i) else x j

theorem expanded (h : Isolated x A S b) (hi : i ∈ A) (hS : 1 < S) (hb : 0 < b)
    (ht : t ∈ Icc (S ^ (2*b)) (S ^ (3*b))) : Expanded x (enlarge x A i t) A S b := by
  have hp := zero_lt_one.trans hS
  have hu := (Real.one_le_rpow hS.le (show 0 ≤ 2*b by positivity)).trans ht.1
  refine ⟨fun j hj => ite_eq_right hj, fun j hj => ?_, fun j hj k hk => ?_⟩
  · rw [enlarge, ite_eq_left hj, dist_eq_norm,
      show x j - (x i + t • (x j - x i)) = (1-t) • (x j - x i) by
        rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hu), ← dist_eq_norm]
    have hh : -(1-t) ≤ S ^ (3*b) := by linarith [ht.2]
    refine (mul_le_mul hh (h.inner j hj i hi) dist_nonneg (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp]
    ring_nf
  · rw [enlarge, enlarge, ite_eq_left hj, ite_eq_left hk, dist_add_left,
      dist_smul₀, dist_sub_right, Real.norm_of_nonneg (zero_le_one.trans hu)]
    exact mul_le_mul_of_nonneg_right ht.1 dist_nonneg

/-- For each given arity and fixed length of the elimination polynomial,
either the shape is already separated or all initial configurations can be
chosen on a single sequence of dyadic contractions with uniform progress. -/
theorem expansion (J : Type) [Fintype J] (m : ℕ) (ha : 0 < a) :
    ∃ α > (0 : ℝ), ∀ᶠ S : ℝ in atTop, ∀ x : J → X,
      (∃ i j, i ≠ j ∧ dist (x i) (x j) < S ^ (-a)) →
      ∃ b ∈ Icc α a, ∃ (A : Finset J) (i : J) (n : ℕ),
        i ∈ A ∧ Isolated x A S b ∧ m < n ∧ ∀ j ≤ m,
          let y := enlarge x A i ((2 : ℝ)^(n-j))
          Expanded x y A S b ∧ product x * S ^ α ≤ product y := by
  obtain ⟨α, hα, hg⟩ := isolate (X := X) J ha
  refine ⟨α, hα, ?_⟩
  have ht := tendsto_rpow_atTop hα
  filter_upwards [hg, eventually_gt_atTop 1, ht.eventually_ge_atTop 2,
    ht.eventually_ge_atTop (2^(m+1)), ht.eventually_ge_atTop (2^Fintype.card (J × J))]
    with S hh hS h₂ hm hJ x hx
  obtain ⟨b, hb, A, h⟩ := hh x hx
  obtain ⟨i, hi, _, _, _⟩ := h.pair
  have hb₀ := hα.trans_le hb.1
  have hle := Real.rpow_le_rpow_of_exponent_le hS.le hb.1
  obtain ⟨n, hn, hs⟩ := dyadic (m := m) hS hb₀ (hm.trans hle)
  refine ⟨b, hb, A, i, n, hi, h, hn, fun j hj => ?_⟩
  have he := expanded h hi hS hb₀ (hs j hj)
  have hpx : 0 ≤ product x := Finset.prod_nonneg fun _ _ => truncated_nonneg _ _
  exact ⟨he, (mul_le_mul_of_nonneg_left hle hpx).trans
    (growth h he hS hb₀ (h₂.trans hle) (hJ.trans hle))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Geometry
