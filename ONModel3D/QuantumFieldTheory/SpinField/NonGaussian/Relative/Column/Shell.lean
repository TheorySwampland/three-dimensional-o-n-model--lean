module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Result

/-! Sum a pointwise envelope on dyadic shells. The diagonal enters
once and the convergence ratio is strictly smaller than one for ρ < 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Encounter NearLeg Threshold
open Charge.Tail (radius radius_sub radius_le)
open Dipole.Label (Far)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ C U K V : ℝ}
    {x z : Site} {i j : ℕ} {f : Site → ℝ} {A : Finset Site}

theorem width_shift (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (i j : ℕ) :
    width ν ρ (i-j) ≤ ((2:ℝ)^j)^ρ * width ν ρ i := by
  have he : (↑(2^i:ℕ) : ℝ) ≤ (2:ℝ)^j * (2:ℝ)^(i-j) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h := width_le hν hρ (Nat.sub_le i j) (by positivity) he
  rw [Nat.cast_pow,Nat.cast_ofNat,budget,Real.rpow_neg (by positivity)] at h
  exact h.trans_eq (by field_simp)

theorem grow (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i : ℕ) :
    (2:ℝ)^(3-ρ) * duration ν ρ i ≤ duration ν ρ (i+1) := by
  rw [duration_eq,duration_eq,pow_succ',Real.mul_rpow (by norm_num) (by positivity),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (budget_mono _ _ (Nat.le_succ i)) (by positivity)

theorem ball_card (ha : ∀ y ∈ A, dist y x < (2:ℝ)^i) :
    (A.card:ℝ) ≤ 8*((2:ℝ)^i)^3 := by
  have hs : A ⊆ cube (fun j => x j - ((2^i:ℕ):ℤ)) (2*2^i) := by
    intro y hy
    refine mem_cube.mpr fun j => ?_
    have ht := (dist_le_pi_dist y x j).trans_lt (ha y hy)
    rw [Int.dist_eq,abs_lt] at ht
    have hh : -((2^i:ℕ):ℤ) < y j - x j ∧ y j - x j < ((2^i:ℕ):ℤ) := by exact_mod_cast ht
    omega
  have ht := Finset.card_le_card hs
  rw [cube_card] at ht
  exact (Nat.cast_le.mpr ht).trans_eq (by push_cast; ring)

theorem shell_sum (hν : IsFreeBoundaryState betaChi ν) (hc : 0 ≤ C)
    (hk : 0 ≤ K) (hu : 0 ≤ U) (hg : K + 64*C ≤ K * 2^(3-ρ))
    (hdiag : f x ≤ K * U * duration ν ρ 0)
    (hs : ∀ j < i, ∀ z ∈ A, (2:ℝ)^j ≤ dist z x → f z ≤ C * U * width ν ρ j)
    (ha : ∀ z ∈ A, dist z x < (2:ℝ)^i) :
    ∑ z ∈ A, f z ≤ K * U * duration ν ρ i := by
  have h0 : 0 ≤ K*U := mul_nonneg hk hu
  induction i generalizing A with
  | zero =>
    have he (z) (hz : z ∈ A) : z = x := by
      have ht := ha z hz
      rw [pow_zero,← radius_sub] at ht
      have hn : radius (z-x) < 1 := by exact_mod_cast ht
      have hh : dist z x = 0 := by rw [← radius_sub,show radius (z-x) = 0 by omega,Nat.cast_zero]
      exact dist_eq_zero.mp hh
    by_cases hx : x ∈ A
    · have hA : A = {x} := Finset.Subset.antisymm
        (fun z hz => Finset.mem_singleton.mpr (he z hz)) (Finset.singleton_subset_iff.mpr hx)
      simpa only [hA,Finset.sum_singleton] using hdiag
    have hA : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun z hz => hx (he z hz ▸ hz))
    rw [hA,Finset.sum_empty]
    exact mul_nonneg h0 (duration_pos hν _ _).le
  | succ i ih =>
    let B := A.filter fun z => dist z x < (2:ℝ)^i
    let D := A.filter fun z => ¬dist z x < (2:ℝ)^i
    have hb := ih (A := B)
      (fun j hj z hz => hs j (by omega) z (Finset.mem_filter.mp hz).1)
      (fun z hz => (Finset.mem_filter.mp hz).2)
    have hd : ∑ z ∈ D, f z ≤ 64*C * U * duration ν ρ i := by
      have he := Finset.sum_le_sum (s := D) fun z hz => hs i (by omega) z
        (Finset.mem_filter.mp hz).1 (le_of_not_gt (Finset.mem_filter.mp hz).2)
      rw [Finset.sum_const,nsmul_eq_mul] at he
      have hh := ball_card (A := D) fun z hz => ha z (Finset.mem_filter.mp hz).1
      have hw := width_pos hν ρ i
      exact he.trans ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq
        (by rw [pow_succ,duration]; ring))
    rw [← Finset.sum_filter_add_sum_filter_not A (fun z => dist z x < (2:ℝ)^i)]
    refine (add_le_add hb hd).trans ?_
    have ht := mul_le_mul_of_nonneg_right hg
      (mul_nonneg hu (duration_pos hν ρ i).le)
    linarith only [ht,mul_le_mul_of_nonneg_left (grow ν ρ i) h0]

theorem exists_shell (hρ : ρ < 3) (C B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ B ≤ K ∧ K + 64*C ≤ K * 2^(3-ρ) := by
  have hp : 1 < (2:ℝ)^(3-ρ) := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨K,hK,hb,hc⟩ := ((Filter.eventually_gt_atTop (0:ℝ)).and
    ((Filter.eventually_ge_atTop B).and
      (Filter.eventually_ge_atTop (64*C/(2^(3-ρ)-1))))).exists
  exact ⟨K,hK,hb,by linarith only [(div_le_iff₀ (by linarith : 0 < (2:ℝ)^(3-ρ)-1)).mp hc]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
