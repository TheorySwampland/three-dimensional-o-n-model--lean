module

public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Block
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! A kernel whose absolute sum over the lattice plane at height `t` is
`o(1/t)` has first moment `o(n)` in the cube of radius `2n`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish

open Filter
open scoped Topology

/-- The absolute sum of an even kernel over each finite part of the plane at
height `t ≥ 1` in the direction `i` is at most `b t`. -/
structure IsLayered (K : Site → ℝ) (i : Fin 3) (b : ℕ → ℝ) : Prop where
  even : ∀ x, K (-x) = K x
  bound : ∀ t : ℕ, 1 ≤ t → ∀ s : Finset Site, (∀ x ∈ s, x i = t) → ∑ x ∈ s, |K x| ≤ b t

variable {K : Site → ℝ} {i : Fin 3} {b : ℕ → ℝ}

theorem IsLayered.two_sided (h : IsLayered K i b) {t : ℕ} (ht : 1 ≤ t) (s : Finset Site)
    (hs : ∀ x ∈ s, (x i).natAbs = t) : ∑ x ∈ s, |K x| ≤ 2 * b t := by
  have hp := h.bound t ht (s.filter fun x => x i = (t : ℤ)) fun x hx => (Finset.mem_filter.mp hx).2
  have hm := h.bound t ht ((s.filter fun x => ¬ x i = (t : ℤ)).map (Equiv.neg Site).toEmbedding)
    fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hy, hn⟩ := Finset.mem_filter.mp hy
      have := hs y hy
      change -y i = t
      omega
  rw [Finset.sum_map] at hm
  simp only [Equiv.coe_toEmbedding, Equiv.neg_apply, h.even] at hm
  rw [← Finset.sum_filter_add_sum_filter_not s fun x => x i = (t : ℤ)]
  linarith

/-- The first moment in the direction `i` over a finite set of bounded height. -/
theorem IsLayered.moment (h : IsLayered K i b) {m : ℕ} (s : Finset Site)
    (hs : ∀ x ∈ s, (x i).natAbs < m) :
    ∑ x ∈ s, |K x| * |(x i : ℝ)| ≤ 2 * ∑ t ∈ Finset.range m, t * b t := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Site => (x i).natAbs)
    (t := Finset.range m) fun x hx => Finset.mem_range.mpr (hs x hx), Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have he : ∑ x ∈ s with (x i).natAbs = t, |K x| * |(x i : ℝ)| =
      (∑ x ∈ s with (x i).natAbs = t, |K x|) * t := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.mem_filter.mp hx).2, Nat.cast_natAbs, Int.cast_abs]
  rw [he]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have := mul_le_mul_of_nonneg_right
      (h.two_sided ht (s.filter fun x => (x i).natAbs = t) fun x hx => (Finset.mem_filter.mp hx).2)
      (Nat.cast_nonneg (α := ℝ) t)
    linarith

/-- The moment is of smaller order than the height. -/
theorem eventually_moment (hb : Tendsto (fun t : ℕ => t * b t) atTop (𝓝 0)) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      2 * ∑ t ∈ Finset.range (2 * n + 1), t * b t ≤ η * n := by
  have hc := hb.cesaro.comp (tendsto_atTop_mono (fun n : ℕ => by
    change n ≤ 2 * n + 1
    omega) tendsto_id : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop)
  filter_upwards [hc.eventually (ge_mem_nhds (show 0 < η / 6 by positivity)),
    eventually_ge_atTop 1] with n hn h₁
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast h₁
  simp only [Function.comp_apply] at hn
  rw [inv_mul_le_iff₀ (by positivity)] at hn
  push_cast at hn
  nlinarith

/-- A quadratic form with a nonnegative difference kernel on the cube is at
most the kernel sum over all differences. -/
theorem sum_mul_le {n : ℕ} {a : Site → ℝ} (ha : IsWeight n a) {g : Site → ℝ}
    (hg : ∀ x, 0 ≤ g x) {G : ℝ}
    (h : ∀ s : Finset Site, (∀ x ∈ s, ∀ i, (x i).natAbs < 2 * n + 1) → ∑ x ∈ s, g x ≤ G) :
    ∑ x ∈ block n, ∑ y ∈ block n, a x * a y * g (y - x) ≤ G := by
  have hr {x : Site} (hx : x ∈ block n) : ∑ y ∈ block n, g (y - x) ≤ G := by
    have := h ((block n).map (Equiv.subRight x).toEmbedding) fun u hu i => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
      have := abs_le.mp (abs_sub_le hx hy i)
      change ((y - x) i).natAbs < _
      omega
    simpa only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.subRight_apply] using this
  have hl {y : Site} (hy : y ∈ block n) : ∑ x ∈ block n, g (y - x) ≤ G := by
    have := h ((block n).map (Equiv.subLeft y).toEmbedding) fun u hu i => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      have := abs_le.mp (abs_sub_le hx hy i)
      change ((y - x) i).natAbs < _
      omega
    simpa only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.subLeft_apply] using this
  have h₁ : ∑ x ∈ block n, ∑ y ∈ block n, a x ^ 2 * g (y - x) ≤ G := by
    simp only [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hr hx)
      (sq_nonneg (a x))).trans_eq ?_
    rw [← Finset.sum_mul, ha.mass, one_mul]
  have h₂ : ∑ x ∈ block n, ∑ y ∈ block n, a y ^ 2 * g (y - x) ≤ G := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hl hy)
      (sq_nonneg (a y))).trans_eq ?_
    rw [← Finset.sum_mul, ha.mass, one_mul]
  have h₃ : ∑ x ∈ block n, ∑ y ∈ block n, a x * a y * g (y - x) ≤
      ∑ x ∈ block n, ∑ y ∈ block n, (a x ^ 2 * g (y - x) + a y ^ 2 * g (y - x)) / 2 := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have := mul_nonneg (sq_nonneg (a x - a y)) (hg (y - x))
    linarith
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at h₃
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish
end
