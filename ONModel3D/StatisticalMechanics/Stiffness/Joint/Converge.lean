module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.System

/-! Convergence of observables in all even moments of a positive functional. It is
stable under sums and products, and the functional is continuous for it. Only the
Cauchy–Schwarz inequality is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter
open scoped Topology

namespace System

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m)

theorem mean_even_nonneg (a : 𝒜) (n : ℕ) : 0 ≤ S.mean (a ^ (2*n)) := by
  rw [two_mul, pow_add]
  exact S.mean_sq_nonneg _

theorem mean_sq_nonneg' (a : 𝒜) : 0 ≤ S.mean (a^2) := by
  rw [sq]
  exact S.mean_sq_nonneg _

/-- The Cauchy–Schwarz inequality. -/
theorem mean_mul_sq_le (a b : 𝒜) : S.mean (a * b) ^ 2 ≤ S.mean (a^2) * S.mean (b^2) := by
  have h (t : ℝ) : 0 ≤ S.mean (a^2) * (t * t) + (2 * S.mean (a * b)) * t + S.mean (b^2) := by
    have h1 := S.mean_sq_nonneg' (t • a + b)
    have h2 : (t • a + b)^2 = (t * t) • a^2 + (2 * t) • (a * b) + b^2 := by
      simp only [Algebra.smul_def, map_mul, map_ofNat]
      ring
    rw [h2, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    linarith only [h1]
  have h3 := discrim_le_zero h
  rw [discrim] at h3
  linarith only [h3]

theorem abs_mean_mul_le (a b : 𝒜) :
    |S.mean (a * b)| ≤ Real.sqrt (S.mean (a^2)) * Real.sqrt (S.mean (b^2)) := by
  rw [← Real.sqrt_mul (S.mean_sq_nonneg' a)]
  exact Real.abs_le_sqrt (S.mean_mul_sq_le a b)

theorem mean_sq_le (a : 𝒜) : S.mean a ^ 2 ≤ S.mean (a^2) := by
  have h := S.mean_mul_sq_le a 1
  rwa [mul_one, one_pow, S.mean_one, mul_one] at h

variable {ι : Type} {l : Filter ι} {a b : ι → 𝒜} {a₀ b₀ : 𝒜}

/-- All even moments of the difference tend to zero. -/
def Conv (l : Filter ι) (a : ι → 𝒜) (a₀ : 𝒜) : Prop :=
  ∀ n : ℕ, 0 < n → Tendsto (fun i => S.mean ((a i - a₀) ^ (2*n))) l (𝓝 0)

variable {S}

/-- A product of two powers tends to zero with one of them. -/
theorem tendsto_mul_of_left {u v : ι → 𝒜} {B : ℝ} (hv : ∀ᶠ i in l, S.mean ((v i)^2) ≤ B)
    (hu : Tendsto (fun i => S.mean ((u i)^2)) l (𝓝 0)) :
    Tendsto (fun i => S.mean (u i * v i)) l (𝓝 0) := by
  have h := (hu.mul_const B).sqrt
  rw [zero_mul, Real.sqrt_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hv] with i hi
  exact Real.abs_le_sqrt ((S.mean_mul_sq_le _ _).trans
    (mul_le_mul_of_nonneg_left hi (S.mean_sq_nonneg' _)))

theorem Conv.of_sub (h : Conv S l (fun i => a i - a₀) 0) : Conv S l a a₀ := by
  simpa only [Conv, sub_zero] using h

theorem Conv.sub_self (h : Conv S l a a₀) : Conv S l (fun i => a i - a₀) 0 := by
  simpa only [Conv, sub_zero] using h

theorem conv_const (a₀ : 𝒜) : Conv S l (fun _ => a₀) a₀ := fun n hn => by
  simp only [_root_.sub_self, zero_pow (by omega : 2 * n ≠ 0), map_zero]
  exact tendsto_const_nhds

private theorem Conv.moment_zero (h : Conv S l a 0) (n : ℕ) :
    ∃ B, ∀ᶠ i in l, S.mean ((a i ^ n)^2) ≤ B := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, Eventually.of_forall fun i => by simp [S.mean_one]⟩
  · refine ⟨1, ((h n hn).eventually_le_const zero_lt_one).mono fun i hi => ?_⟩
    rwa [sub_zero, mul_comm, pow_mul] at hi

private theorem Conv.add_zero (ha : Conv S l a 0) (hb : Conv S l b 0) :
    Conv S l (fun i => a i + b i) 0 := by
  intro n hn
  simp only [sub_zero, add_pow, map_sum]
  rw [← Finset.sum_const_zero (s := Finset.range (2*n+1))]
  refine tendsto_finsetSum _ fun j hj => ?_
  have he (i : ι) : S.mean (a i ^ j * b i ^ (2*n-j) * ((2*n).choose j : 𝒜)) =
      S.mean (a i ^ j * b i ^ (2*n-j)) * ((2*n).choose j : ℝ) := by
    rw [mul_comm _ ((2*n).choose j : 𝒜), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]
  simp only [he]
  rw [← zero_mul (((2*n).choose j : ℝ))]
  refine Tendsto.mul_const _ ?_
  rcases j.eq_zero_or_pos with rfl | h0
  · simpa only [pow_zero, one_mul, Nat.sub_zero, sub_zero] using hb n hn
  · obtain ⟨B, hB⟩ := hb.moment_zero (2*n-j)
    refine tendsto_mul_of_left hB ((ha j h0).congr fun i => ?_)
    rw [sub_zero, mul_comm, pow_mul]

theorem Conv.add (ha : Conv S l a a₀) (hb : Conv S l b b₀) :
    Conv S l (fun i => a i + b i) (a₀ + b₀) :=
  Conv.of_sub <| by simpa only [add_sub_add_comm] using ha.sub_self.add_zero hb.sub_self

private theorem Conv.mul_fixed (ha : Conv S l a 0) (b₀ : 𝒜) :
    Conv S l (fun i => a i * b₀) 0 := by
  intro n hn
  simp only [sub_zero, mul_pow]
  refine tendsto_mul_of_left (Eventually.of_forall fun _ => le_rfl)
    ((ha (2*n) (by omega)).congr fun i => ?_)
  rw [sub_zero, ← pow_mul, mul_comm (2*n) 2]

private theorem Conv.mul_zero (ha : Conv S l a 0) (hb : Conv S l b 0) :
    Conv S l (fun i => a i * b i) 0 := by
  intro n hn
  simp only [sub_zero, mul_pow]
  obtain ⟨B, hB⟩ := hb.moment_zero (2*n)
  refine tendsto_mul_of_left hB ((ha (2*n) (by omega)).congr fun i => ?_)
  rw [sub_zero, ← pow_mul, mul_comm (2*n) 2]

theorem Conv.mul (ha : Conv S l a a₀) (hb : Conv S l b b₀) :
    Conv S l (fun i => a i * b i) (a₀ * b₀) := by
  have h := ((ha.sub_self.mul_zero hb.sub_self).add_zero (ha.sub_self.mul_fixed b₀)).add_zero
    (hb.sub_self.mul_fixed a₀)
  refine Conv.of_sub ?_
  convert h using 2
  ring

theorem Conv.sum {J : Type} (s : Finset J) {a : J → ι → 𝒜} {a₀ : J → 𝒜}
    (h : ∀ j ∈ s, Conv S l (a j) (a₀ j)) :
    Conv S l (fun i => ∑ j ∈ s, a j i) (∑ j ∈ s, a₀ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using conv_const 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Conv.prod {J : Type} (s : Finset J) {a : J → ι → 𝒜} {a₀ : J → 𝒜}
    (h : ∀ j ∈ s, Conv S l (a j) (a₀ j)) :
    Conv S l (fun i => ∏ j ∈ s, a j i) (∏ j ∈ s, a₀ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using conv_const 1
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Conv.pow (h : Conv S l a a₀) (n : ℕ) : Conv S l (fun i => a i ^ n) (a₀ ^ n) := by
  simpa only [Finset.prod_const, Finset.card_range] using
    Conv.prod (Finset.range n) (a := fun _ => a) (a₀ := fun _ => a₀) fun _ _ => h

theorem Conv.mean (h : Conv S l a a₀) : Tendsto (fun i => S.mean (a i)) l (𝓝 (S.mean a₀)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h1 := (h 1 one_pos).sqrt
  rw [Real.sqrt_zero] at h1
  refine squeeze_zero_norm (fun i => ?_) h1
  rw [← map_sub, mul_one]
  exact Real.abs_le_sqrt (S.mean_sq_le _)

end System

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
