module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Factor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Rectangle

/-! The largest singular value of a matrix from the square sums of blocks which overlap finitely
often, and the interpolation of the Schatten norms between it and the square sum. For corollary 4
of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset Matrix
open Schatten

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

theorem top_block {G : Type} [DecidableEq G] (M : Matrix m n ℝ) (f : m → G) (N : n → Finset G)
    (hN : ∀ x q, M x q ≠ 0 → f x ∈ N q) {b : ℕ} (hb : ∀ q, #(N q) ≤ b) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ g, ∑ x with f x = g, ∑ q, M x q ^ 2 ≤ s ^ 2) : top M ≤ √b * s := by
  refine top_le_of_dot (by positivity) fun v => ?_
  have h1 (x : m) : (M *ᵥ v) x ^ 2 ≤ (∑ q, M x q ^ 2) * ∑ q with f x ∈ N q, v q ^ 2 := by
    have e : (M *ᵥ v) x = ∑ q with f x ∈ N q, M x q * v q := by
      rw [mulVec, dotProduct, sum_filter]
      refine sum_congr rfl fun q _ => ?_
      split_ifs with h
      · rfl
      · rw [not_not.1 (mt (hN x q) h), zero_mul]
    rw [e]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun q _ => sq_nonneg _))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => sq_nonneg _
  have hv (g : G) : 0 ≤ ∑ q with g ∈ N q, v q ^ 2 := sum_nonneg fun q _ => sq_nonneg _
  calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = ∑ x, (M *ᵥ v) x ^ 2 := sum_congr rfl fun x _ => (sq _).symm
    _ ≤ ∑ x, (∑ q, M x q ^ 2) * ∑ q with f x ∈ N q, v q ^ 2 := sum_le_sum fun x _ => h1 x
    _ = ∑ g ∈ univ.image f, ∑ x with f x = g, (∑ q, M x q ^ 2) * ∑ q with f x ∈ N q, v q ^ 2 :=
        (sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem f (mem_univ x)) _).symm
    _ = ∑ g ∈ univ.image f, (∑ x with f x = g, ∑ q, M x q ^ 2) * ∑ q with g ∈ N q, v q ^ 2 := by
        refine sum_congr rfl fun g _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
    _ ≤ ∑ g ∈ univ.image f, s ^ 2 * ∑ q with g ∈ N q, v q ^ 2 :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hs g) (hv g)
    _ = s ^ 2 * ∑ q, ∑ g ∈ univ.image f, if g ∈ N q then v q ^ 2 else 0 := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun g _ => sum_filter _ _
    _ ≤ s ^ 2 * ∑ q, b * v q ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (sq_nonneg _)
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast (card_le_card fun g hg => (mem_filter.1 hg).2).trans (hb q)
    _ = (√b * s) ^ 2 * (v ⬝ᵥ v) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_sum, dotProduct]
        simp only [sq]; ring

/-- The interpolation between the largest singular value and the square sum. -/
theorem norm_interpolate {p : ℝ} (hp : 2 ≤ p) (M : Matrix m n ℝ) {c t : ℝ} (hc : top M ≤ c)
    (ht : ∑ x, ∑ q, M x q ^ 2 ≤ t) : Schatten.norm p M ≤ (c ^ (p - 2) * t) ^ (1 / p) := by
  have hc0 := (top_nonneg M).trans hc
  rw [Schatten.norm]
  refine Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (singular_nonneg M i) _) ?_
    (by positivity)
  have h1 (i : n) : singular M i ^ p ≤ c ^ (p - 2) * singular M i ^ 2 := by
    rcases (singular_nonneg M i).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith)]
      simp
    · have e : singular M i ^ p = singular M i ^ (p - 2) * singular M i ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add h]; congr 1; push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h.le ((singular_le_top M i).trans hc)
        (by linarith)) (sq_nonneg _)
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) ht) (Real.rpow_nonneg hc0 _)
  have h2 := norm_rpow (p := 2) (by norm_num) M
  simp only [Real.rpow_ofNat] at h2
  rw [← h2, norm_two_sq]

theorem top_add_le (A B : Matrix m n ℝ) : top (A + B) ≤ top A + top B := by
  have hA := top_nonneg A
  have hB := top_nonneg B
  refine top_le_of_dot (add_nonneg hA hB) fun x => ?_
  have h1 := mulVec_dot_le A x
  have h2 := mulVec_dot_le B x
  have h0 : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg' x
  have h3 := dot_le_sqrt (A *ᵥ x) (B *ᵥ x)
  have a1 : √((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) ≤ top A * √(x ⬝ᵥ x) := by
    rw [← Real.sqrt_sq hA, ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt h1
  have a2 : √((B *ᵥ x) ⬝ᵥ (B *ᵥ x)) ≤ top B * √(x ⬝ᵥ x) := by
    rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt h2
  have a3 : (A *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ top A * top B * (x ⬝ᵥ x) := by
    refine h3.trans ((mul_le_mul a1 a2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
    calc _ = top A * top B * (√(x ⬝ᵥ x) * √(x ⬝ᵥ x)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt h0]
  rw [add_mulVec, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (B *ᵥ x) (A *ᵥ x)]
  nlinarith

theorem top_sum_le {ι : Type} (s : Finset ι) (A : ι → Matrix m n ℝ) :
    top (∑ i ∈ s, A i) ≤ ∑ i ∈ s, top (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact top_le_of_dot le_rfl fun x => by simp
  | insert i s hi h =>
    rw [sum_insert hi, sum_insert hi]
    exact (top_add_le _ _).trans (add_le_add le_rfl h)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
