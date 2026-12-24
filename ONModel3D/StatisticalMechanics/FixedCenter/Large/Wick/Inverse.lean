module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Descent
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The inverse of a strictly diagonally dominant matrix with nonpositive
off-diagonal entries is a limit of sums of nonnegative rank-one matrices,
dimer-hit/color-wick.md, lines 185–212. The expansion pairs an even power of the
transfer matrix with the next odd power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Finset Filter Matrix
open scoped Topology

theorem blend_eq_sum {ι : Type*} (L : List (ι → ℝ)) (s t : ι) :
    blend L s t = (L.map fun y => y s * y t).sum := by
  induction L with
  | nil => rfl
  | cons y L ih => rw [List.map_cons, List.sum_cons, ← ih, add_comm]; rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {d : V → ℝ}

omit [DecidableEq V] in
private theorem exists_ratio (h : ∀ x, ∑ y, J x y < d x) (hd : ∀ x, 0 < d x) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ x, ∑ y, (d x)⁻¹ * J x y ≤ θ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, le_rfl, one_pos, fun x => hV.elim x⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x => ∑ y, (d x)⁻¹ * J x y
  refine ⟨max 0 (∑ y, (d x₀)⁻¹ * J x₀ y), le_max_left _ _, max_lt one_pos ?_,
    fun x => (hx₀ x).trans (le_max_right _ _)⟩
  rw [← mul_sum, inv_mul_lt_iff₀ (hd x₀), mul_one]
  exact h x₀

/-- The Green function with its decomposition. -/
theorem exists_inverse (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (h : ∀ x, ∑ y, J x y < d x) :
    ∃ G : V → V → ℝ, (∀ u w : V → ℝ, (∀ x, d x * u x - ∑ y, J x y * u y = w x) →
        ∀ x, u x = ∑ y, G x y * w y) ∧
      ∃ L : ℕ → List (V → ℝ), (∀ n, ∀ y ∈ L n, ∀ s, 0 ≤ y s) ∧
        ∀ s t, Tendsto (fun n => blend (L n) s t) atTop (𝓝 (G s t)) := by
  have hd (x) : 0 < d x := (sum_nonneg fun y _ => hJ0 x y).trans_lt (h x)
  let A : Matrix V V ℝ := Matrix.of J
  let D : Matrix V V ℝ := diagonal fun x => (d x)⁻¹
  let E : Matrix V V ℝ := diagonal d
  let M := E - A
  have hDE : D * E = 1 := by
    simp only [D, E, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext x
    exact inv_mul_cancel₀ (hd x).ne'
  have hdet : M.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun x => ?_
    have h1 : ∑ y ∈ univ.erase x, ‖M x y‖ = ∑ y ∈ univ.erase x, J x y :=
      sum_congr rfl fun y hy => by
        have hxy : x ≠ y := (ne_of_mem_erase hy).symm
        simp only [M, E, A, Matrix.sub_apply, diagonal_apply_ne _ hxy, of_apply, zero_sub, norm_neg,
          Real.norm_eq_abs, abs_of_nonneg (hJ0 x y)]
    have h2 : M x x = d x - J x x := by simp [M, E, A]
    have h3 := h x
    rw [← add_sum_erase _ _ (mem_univ x)] at h3
    rw [h1, h2]
    exact (lt_sub_iff_add_lt'.mpr h3).trans_le (le_abs_self _)
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let G := M⁻¹
  have hGM : G * M = 1 := nonsing_inv_mul M hMu
  have hMG : M * G = 1 := mul_nonsing_inv M hMu
  let K := D * A
  have hK0 : ∀ m x y, 0 ≤ (K ^ m) x y := by
    intro m
    induction m with
    | zero =>
      intro x y
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ m ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      refine sum_nonneg fun z _ => mul_nonneg (ih x z) ?_
      simp only [K, D, A, diagonal_mul, of_apply]
      exact mul_nonneg (inv_nonneg.mpr (hd z).le) (hJ0 z y)
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_ratio h hd
  have hKs : ∀ m x, ∑ y, (K ^ m) x y ≤ θ ^ m := by
    intro m
    induction m with
    | zero => intro x; simp [Matrix.one_apply]
    | succ m ih =>
      intro x
      simp only [pow_succ, Matrix.mul_apply]
      rw [sum_comm]
      calc ∑ z, ∑ y, (K ^ m) x z * K z y ≤ ∑ z, (K ^ m) x z * θ := by
            refine sum_le_sum fun z _ => ?_
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (hK0 m x z)
            simpa only [K, D, A, diagonal_mul, of_apply] using hθ z
        _ ≤ θ ^ m * θ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (ih x) hθ0
  have hKlim (x y) : Tendsto (fun m => (K ^ m) x y) atTop (𝓝 0) :=
    squeeze_zero (fun m => hK0 m x y) (fun m => (single_le_sum (f := fun y => (K ^ m) x y)
      (fun y _ => hK0 m x y) (mem_univ y)).trans (hKs m x))
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1)
  have hD : D = (1 - K) * G := by
    have : (1 - K) = D * M := by simp only [M, K, mul_sub, hDE]
    rw [this, mul_assoc, hMG, mul_one]
  let B (m : ℕ) : Matrix V V ℝ := K ^ m * D
  have hB0 (m x y) : 0 ≤ B m x y := by
    simp only [B, D, mul_diagonal]
    exact mul_nonneg (hK0 m x y) (inv_nonneg.mpr (hd y).le)
  have hBt (m) : (B m)ᵀ = B m := by
    have hAt : Aᵀ = A := by
      ext x y
      exact hJ y x
    have hDt : Dᵀ = D := diagonal_transpose _
    have hs : ∀ m, (A * D) ^ m = (A * D) ^ m := fun _ => rfl
    have hc : ∀ m : ℕ, D * (A * D) ^ m = (D * A) ^ m * D := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mul_assoc, ih, pow_succ]; simp only [mul_assoc]
    simp only [B, K]
    rw [transpose_mul, transpose_pow, transpose_mul, hAt, hDt, hc]
  have hstep (m : ℕ) : B m * (E + A) * B m = K ^ (2 * m) * G - K ^ (2 * (m + 1)) * G := by
    have h1 : B m * (E + A) = K ^ m * (1 + K) := by
      simp only [B, K]
      rw [mul_assoc, mul_add, hDE]
    have h2 : (1 + K) * K ^ m = K ^ m * (1 + K) := by
      rw [add_mul, mul_add, one_mul, mul_one, ← pow_succ, ← pow_succ']
    rw [h1]
    simp only [B]
    rw [hD]
    calc K ^ m * (1 + K) * (K ^ m * ((1 - K) * G)) =
          K ^ m * ((1 + K) * K ^ m) * ((1 - K) * G) := by simp only [mul_assoc]
      _ = K ^ m * K ^ m * ((1 + K) * (1 - K)) * G := by rw [h2]; simp only [mul_assoc]
      _ = K ^ (2 * m) * (1 - K ^ 2) * G := by
          rw [← pow_add, two_mul]
          congr 2
          noncomm_ring
      _ = _ := by
          rw [mul_sub, mul_one, ← pow_add, sub_mul]
          rfl
  let edge (m : ℕ) (e : V × V) : V → ℝ := fun s => √(J e.1 e.2 / 2) * (B m s e.1 + B m s e.2)
  let node (m : ℕ) (x : V) : V → ℝ := fun s => √(d x - ∑ y, J x y) * B m s x
  let level (m : ℕ) : List (V → ℝ) :=
    (univ : Finset (V × V)).toList.map (edge m) ++ (univ : Finset V).toList.map (node m)
  have hlevel (m s t) : blend (level m) s t = (B m * (E + A) * B m) s t := by
    rw [blend_eq_sum]
    simp only [level, List.map_append, List.sum_append, List.map_map]
    have h1 : ((univ : Finset (V × V)).toList.map ((fun y => y s * y t) ∘ edge m)).sum =
        ∑ e : V × V, J e.1 e.2 / 2 * ((B m s e.1 + B m s e.2) * (B m t e.1 + B m t e.2)) := by
      rw [← sum_map_toList]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      have := Real.mul_self_sqrt (div_nonneg (hJ0 e.1 e.2) zero_le_two)
      simp only [Function.comp, edge]
      linear_combination ((B m s e.1 + B m s e.2) * (B m t e.1 + B m t e.2)) * this
    have h2 : ((univ : Finset V).toList.map ((fun y => y s * y t) ∘ node m)).sum =
        ∑ x, (d x - ∑ y, J x y) * (B m s x * B m t x) := by
      rw [← sum_map_toList]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      have := Real.mul_self_sqrt (sub_nonneg.mpr (h x).le)
      simp only [Function.comp, node]
      linear_combination (B m s x * B m t x) * this
    have h3 (x) : B m x t = B m t x := congrFun (congrFun (hBt m) t) x
    have h4 : (B m * (E + A) * B m) s t =
        ∑ x, d x * (B m s x * B m t x) + ∑ x, ∑ y, J x y * (B m s x * B m t y) := by
      rw [mul_add, add_mul, Matrix.add_apply]
      congr 1
      · rw [Matrix.mul_apply]
        refine sum_congr rfl fun x _ => ?_
        simp only [E, mul_diagonal]
        rw [h3]
        ring
      · rw [Matrix.mul_apply, sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [Matrix.mul_apply, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [h3]
        simp only [A, of_apply]
        ring
    rw [h1, h2, h4, Fintype.sum_prod_type]
    have h5 : ∑ x, ∑ y, J x y / 2 * ((B m s x + B m s y) * (B m t x + B m t y)) =
        (∑ x, ∑ y, J x y / 2 * (B m s x * B m t x) + ∑ x, ∑ y, J x y / 2 * (B m s y * B m t y)) +
          (∑ x, ∑ y, J x y / 2 * (B m s x * B m t y) +
            ∑ x, ∑ y, J x y / 2 * (B m s y * B m t x)) := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    have h6 : ∑ x, ∑ y, J x y / 2 * (B m s y * B m t y) =
        ∑ x, ∑ y, J x y / 2 * (B m s x * B m t x) := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hJ]
    have h7 : ∑ x, ∑ y, J x y / 2 * (B m s y * B m t x) =
        ∑ x, ∑ y, J x y / 2 * (B m s x * B m t y) := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hJ]
    have h8 (f : V → V → ℝ) : ∑ x, ∑ y, J x y / 2 * f x y + ∑ x, ∑ y, J x y / 2 * f x y =
        ∑ x, ∑ y, J x y * f x y := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [h5, h6, h7, h8 fun x _ => B m s x * B m t x, h8 fun x y => B m s x * B m t y]
    simp only [sub_mul, sum_sub_distrib, sum_mul]
    ring
  let L (n : ℕ) : List (V → ℝ) := (List.range n).flatMap level
  have hblend (n s t) : blend (L n) s t = G s t - (K ^ (2 * n) * G) s t := by
    induction n with
    | zero => simp [L, blend]
    | succ n ih =>
      have e : L (n + 1) = L n ++ level n := by
        simp only [L, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [blend_eq_sum, e, List.map_append, List.sum_append, ← blend_eq_sum, ← blend_eq_sum, ih,
        hlevel, hstep, Matrix.sub_apply]
      ring
  refine ⟨G, ?_, L, ?_, ?_⟩
  · intro u w huw x
    have h1 : M *ᵥ u = w := by
      funext x
      rw [← huw x]
      simp only [M, sub_mulVec, Pi.sub_apply, E, mulVec_diagonal]
      rfl
    have h2 : u = G *ᵥ w := by rw [← h1, mulVec_mulVec, hGM, one_mulVec]
    exact congrFun h2 x
  · intro n y hy s
    simp only [L, List.mem_flatMap, level, List.mem_append, List.mem_map] at hy
    obtain ⟨m, -, ⟨e, -, rfl⟩ | ⟨x, -, rfl⟩⟩ := hy
    · exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (hB0 m s e.1) (hB0 m s e.2))
    · exact mul_nonneg (Real.sqrt_nonneg _) (hB0 m s x)
  · intro s t
    simp only [hblend]
    have h1 : Tendsto (fun n => (K ^ (2 * n) * G) s t) atTop (𝓝 0) := by
      simp only [Matrix.mul_apply]
      have : Tendsto (fun n : ℕ => ∑ x, (K ^ (2 * n)) s x * G x t) atTop (𝓝 (∑ x, 0 * G x t)) :=
        tendsto_finsetSum _ fun x _ => ((hKlim s x).comp
          (tendsto_id.const_mul_atTop' two_pos)).mul_const _
      simpa using this
    simpa using tendsto_const_nhds.sub h1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
