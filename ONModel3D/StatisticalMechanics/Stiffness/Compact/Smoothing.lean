module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Grid
public import Mathlib.Algebra.Order.Chebyshev

/-! The error of the finite rank approximation of an array at one site is at most
the mean of the increments over a small box, and an error of the Riemann sums
of the densities.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open QuantumFieldTheory.SpinField.Critical (RealTest)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {M R n : ℕ} {κ δ : ℝ} {h ψ : Fin n → RealTest}

theorem smoothed_eq (M R : ℕ) (h ψ : Fin n → RealTest) (u : Site → ℝ) (x : Site) :
    smoothed M R h ψ u x = ∑ y ∈ box ((M + 1) * R),
      (∑ j, sample R (h j) x * sample R (ψ j) y) / (R:ℝ) ^ 3 * u y := by
  simp only [smoothed, average, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem weighted_sq_le (S : Finset Site) {a d : Site → ℝ} (ha : ∀ y ∈ S, 0 ≤ a y) :
    (∑ y ∈ S, a y * d y) ^ 2 ≤ (∑ y ∈ S, a y) * ∑ y ∈ S, a y * d y ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S ha
    (fun y hy => mul_nonneg (ha y hy) (sq_nonneg _)) fun y _ => le_of_eq ?_
  ring

theorem smoothed_sq_le (hκ : 0 < κ) (hR : 1 ≤ R) (hP : Partition κ M h ψ) (hδ : δ ≤ 1)
    (hw : ∀ j, |average (M + 1) R (ψ j) (fun _ => 1) - 1| ≤ δ) (u : Site → ℝ) {x : Site}
    (hx : x ∈ box (M * R)) :
    (u x - smoothed M R h ψ u x) ^ 2 ≤ 2 * δ ^ 2 * u x ^ 2 +
      32 / (κ * R) ^ 3 * ∑ k ∈ box ⌊κ * R⌋₊, (u (x + k) - u x) ^ 2 := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  let S := box ((M + 1) * R)
  let H (j : Fin n) := sample R (h j) x
  have hH (j : Fin n) : 0 ≤ H j := hP.nonneg j _
  have hψ (j : Fin n) (y : Site) : 0 ≤ sample R (ψ j) y := hP.nonneg_density j _
  have hH1 : ∑ j, H j = 1 := by
    refine hP.sum_one _ fun i => ?_
    rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
    exact_mod_cast abs_le.mpr ((Pressure.box_mem_iff _ _).mp hx i)
  let a (y : Site) : ℝ := (∑ j, H j * sample R (ψ j) y) / (R:ℝ) ^ 3
  have ha (y : Site) : 0 ≤ a y :=
    div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hH j) (hψ j y)) (by positivity)
  have hA : |∑ y ∈ S, a y - 1| ≤ δ := by
    have e : ∑ y ∈ S, a y - 1 = ∑ j, H j * (average (M + 1) R (ψ j) (fun _ => 1) - 1) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hH1]
      congr 1
      have := smoothed_eq M R h ψ (fun _ => 1) x
      simp only [mul_one] at this
      exact this.symm
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |H j * (average (M + 1) R (ψ j) (fun _ => 1) - 1)| ≤ ∑ j, H j * δ :=
          Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_nonneg (hH j)]
            exact mul_le_mul_of_nonneg_left (hw j) (hH j)
      _ = δ := by rw [← Finset.sum_mul, hH1, one_mul]
  have hA2 : ∑ y ∈ S, a y ≤ 2 := by linarith [(abs_le.mp hA).2]
  have hsup (y : Site) : a y ≤ 8 / (κ * R) ^ 3 := by
    have h1 : ∑ j, H j * sample R (ψ j) y ≤ ∑ j, H j * (8 / κ ^ 3) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hP.density_le j _) (hH j)
    rw [← Finset.sum_mul, hH1, one_mul] at h1
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [div_div, ← mul_pow]
  have hnear (y : Site) (hy : a y ≠ 0) : y - x ∈ box ⌊κ * R⌋₊ := by
    obtain ⟨j, hj⟩ : ∃ j, H j * sample R (ψ j) y ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hy (by simp only [a, hn, Finset.sum_const_zero, zero_div])
    refine (Pressure.box_mem_iff _ _).mpr fun i => abs_le.mp ?_
    have h1 := hP.near j _ _ (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hj) i
    rw [← sub_div, abs_div, abs_of_pos hR0, div_le_iff₀ hR0, abs_sub_comm] at h1
    have h2 : (((y - x) i).natAbs : ℝ) ≤ κ * R := by
      rw [Nat.cast_natAbs, Pi.sub_apply]
      push_cast
      exact h1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.le_floor h2
  have h1 : ∑ y ∈ S, a y * (u y - u x) ^ 2 ≤
      8 / (κ * R) ^ 3 * ∑ k ∈ box ⌊κ * R⌋₊, (u (x + k) - u x) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_filter_ne_zero]
    have hsub : (S.filter fun y => a y * (u y - u x) ^ 2 ≠ 0) ⊆
        (box ⌊κ * R⌋₊).map (addLeftEmbedding x) := fun y hy => by
      have h0 := (Finset.mem_filter.mp hy).2
      refine Finset.mem_map.mpr ⟨y - x, hnear y (left_ne_zero_of_mul h0), ?_⟩
      exact add_sub_cancel x y
    refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hsup y)
      (sq_nonneg (u y - u x))).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
      mul_nonneg (by positivity) (sq_nonneg _)).trans_eq ?_
    rw [Finset.sum_map]
    rfl
  have h2 := weighted_sq_le S (d := fun y => u y - u x) fun y _ => ha y
  have h3 : (∑ y ∈ S, a y) * ∑ y ∈ S, a y * (u y - u x) ^ 2 ≤
      2 * (8 / (κ * R) ^ 3 * ∑ k ∈ box ⌊κ * R⌋₊, (u (x + k) - u x) ^ 2) :=
    mul_le_mul hA2 h1 (Finset.sum_nonneg fun y _ => mul_nonneg (ha y) (sq_nonneg _)) (by norm_num)
  have h4 : u x - smoothed M R h ψ u x =
      -(∑ y ∈ S, a y - 1) * u x - ∑ y ∈ S, a y * (u y - u x) := by
    rw [smoothed_eq]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change u x - ∑ y ∈ S, a y * u y = _
    ring
  have h5 : (∑ y ∈ S, a y - 1) ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs (∑ y ∈ S, a y - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (u x))
  rw [h4]
  have h7 : 32 / (κ * R) ^ 3 * ∑ k ∈ box ⌊κ * R⌋₊, (u (x + k) - u x) ^ 2 =
      4 * (8 / (κ * R) ^ 3 * ∑ k ∈ box ⌊κ * R⌋₊, (u (x + k) - u x) ^ 2) := by ring
  rw [h7]
  nlinarith [sq_nonneg (-(∑ y ∈ S, a y - 1) * u x + ∑ y ∈ S, a y * (u y - u x))]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
