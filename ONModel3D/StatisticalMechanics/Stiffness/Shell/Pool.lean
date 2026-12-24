module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The means of an array over boxes with growing sides. If one side is doubled,
the mean changes by the divergence of an explicit local field, so an array is the
divergence of a sum of such fields and a mean over a large cube. This finite form
of continuity/scalar-variance/shell.md (15) does not use the Green kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

variable {v : Fin 3 → ℕ} {f : Site → ℝ} {x : Site} {k : Fin 3}

/-- The box with corner zero and sides v. -/
def grid (v : Fin 3 → ℕ) : Finset Site := Fintype.piFinset fun j => Finset.Ico (0:ℤ) (v j)

theorem mem_grid {z : Site} : z ∈ grid v ↔ ∀ j, 0 ≤ z j ∧ z j < v j := by
  simp [grid]

theorem grid_card (v : Fin 3 → ℕ) : (grid v).card = ∏ j, v j := by
  simp [grid, Fintype.card_piFinset]

/-- The mean of an array over a box with corner x. -/
def pool (v : Fin 3 → ℕ) (f : Site → ℝ) (x : Site) : ℝ :=
  (∑ z ∈ grid v, f (x + z)) / (∏ j, v j : ℕ)

/-- The local field in the direction k. -/
def stream (v : Fin 3 → ℕ) (k : Fin 3) (f : Site → ℝ) (x : Site) : ℝ :=
  -(∑ i ∈ Finset.range (v k) ×ˢ grid v, f (x + (i.1 + 1 : ℕ) • (Pi.single k 1 : Site) + i.2)) /
    (2 * (∏ j, v j : ℕ))

/-- A box with one side doubled is the union of two boxes. -/
theorem sum_grid_double (v : Fin 3 → ℕ) (k : Fin 3) (F : Site → ℝ) :
    ∑ z ∈ grid (Function.update v k (2 * v k)), F z =
      ∑ z ∈ grid v, F z + ∑ z ∈ grid v, F (v k • (Pi.single k 1 : Site) + z) := by
  classical
  let e : Site := v k • (Pi.single k 1 : Site)
  have he (j : Fin 3) : e j = if j = k then (v k : ℤ) else 0 := by
    by_cases h : j = k
    · subst h
      simp [e]
    · simp [e, h]
  have h1 := Finset.sum_map (grid v) (addLeftEmbedding e) F
  simp only [addLeftEmbedding_apply] at h1
  rw [← h1, ← Finset.sum_union]
  · refine Finset.sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
    rw [Finset.mem_union, Finset.mem_map]
    constructor
    · intro hz
      have h2 := mem_grid.mp hz
      have hk := h2 k
      rw [Function.update_self] at hk
      push_cast at hk
      by_cases h : z k < v k
      · refine .inl (mem_grid.mpr fun j => ?_)
        by_cases hj : j = k
        · subst hj
          exact ⟨hk.1, h⟩
        · have := h2 j
          rwa [Function.update_of_ne hj] at this
      · refine .inr ⟨z - e, mem_grid.mpr fun j => ?_, add_sub_cancel _ _⟩
        rw [Pi.sub_apply, he]
        by_cases hj : j = k
        · subst hj
          rw [ite_eq_left rfl]
          omega
        · have := h2 j
          rw [Function.update_of_ne hj] at this
          rw [ite_eq_right hj]
          omega
    · rintro (hz | ⟨w, hw, rfl⟩)
      · refine mem_grid.mpr fun j => ?_
        have := mem_grid.mp hz j
        by_cases hj : j = k
        · subst hj
          rw [Function.update_self]
          push_cast
          omega
        · rwa [Function.update_of_ne hj]
      · refine mem_grid.mpr fun j => ?_
        have := mem_grid.mp hw j
        rw [addLeftEmbedding_apply, Pi.add_apply, he]
        by_cases hj : j = k
        · subst hj
          rw [Function.update_self, ite_eq_left rfl]
          push_cast
          omega
        · rw [Function.update_of_ne hj, ite_eq_right hj]
          omega
  · refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz'
    have h2 := (mem_grid.mp hz k).2
    have h3 := (mem_grid.mp hw k).1
    rw [addLeftEmbedding_apply, Pi.add_apply, he, ite_eq_left rfl] at h2
    omega

/-- The change of the mean is a divergence. -/
theorem pool_sub_double (hv : ∀ j, 0 < v j) (k : Fin 3) (f : Site → ℝ) (x : Site) :
    pool v f x - pool (Function.update v k (2 * v k)) f x =
      stream v k f x - stream v k f (x - Pi.single k 1) := by
  let e : Site := Pi.single k 1
  let P : ℝ := (∏ j, v j : ℕ)
  have hP : 0 < P := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hv j)
  have h1 : ((∏ j, Function.update v k (2 * v k) j : ℕ) : ℝ) = 2 * P := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase, mul_assoc,
      Finset.mul_prod_erase Finset.univ v (Finset.mem_univ k), Nat.cast_mul, Nat.cast_ofNat]
  let A (n : ℕ) : ℝ := ∑ z ∈ grid v, f (x + n • e + z)
  have h2 : ∑ i ∈ Finset.range (v k) ×ˢ grid v, f (x + (i.1 + 1 : ℕ) • e + i.2) =
      ∑ n ∈ Finset.range (v k), A (n + 1) := Finset.sum_product _ _ _
  have h3 : ∑ i ∈ Finset.range (v k) ×ˢ grid v, f (x - e + (i.1 + 1 : ℕ) • e + i.2) =
      ∑ n ∈ Finset.range (v k), A n := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun z _ => ?_
    congr 2
    rw [succ_nsmul]
    abel
  have h4 := Finset.sum_range_sub A (v k)
  rw [Finset.sum_sub_distrib] at h4
  have h5 : ∑ z ∈ grid (Function.update v k (2 * v k)), f (x + z) = A 0 + A (v k) := by
    rw [sum_grid_double]
    simp only [A, zero_smul, zero_add, add_assoc]
    rfl
  have h6 : ∑ z ∈ grid v, f (x + z) = A 0 := by simp [A]
  rw [pool, pool, stream, stream, h1, h5, h6, h2, h3]
  change A 0 / P - (A 0 + A (v k)) / (2 * P) = -(_) / (2 * P) - -(_) / (2 * P)
  field_simp
  linarith

/-- The sides between two consecutive cubes. -/
def side (m k : ℕ) (j : Fin 3) : ℕ := if (j : ℕ) < k then 2 ^ (m + 1) else 2 ^ m

theorem side_pos (m k : ℕ) (j : Fin 3) : 0 < side m k j := by
  unfold side
  split_ifs <;> positivity

theorem side_le (m k : ℕ) (j : Fin 3) : 2 ^ m ≤ side m k j ∧ side m k j ≤ 2 ^ (m + 1) := by
  unfold side
  have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ m)
  split_ifs <;> exact ⟨by omega, by omega⟩

theorem side_self (m : ℕ) (k : Fin 3) : side m k k = 2 ^ m := by simp [side]

theorem side_step (m : ℕ) (k : Fin 3) :
    Function.update (side m k) k (2 * side m k k) = side m (k + 1) := by
  funext j
  by_cases h : j = k
  · subst h
    rw [Function.update_self, side_self]
    simp [side, pow_succ, mul_comm]
  · rw [Function.update_of_ne h]
    have h1 : (j : ℕ) ≠ k := fun h2 => h (Fin.ext h2)
    simp only [side]
    congr 1
    exact propext (by omega)

/-- The sum of the local fields of all scales below 2 ^ M. -/
def potentialField (M : ℕ) (k : Fin 3) (f : Site → ℝ) (x : Site) : ℝ :=
  ∑ m ∈ Finset.range M, stream (side m k) k f x

/-- An array is the divergence of a field up to a mean over a large cube. -/
theorem eq_divergence (M : ℕ) (f : Site → ℝ) (x : Site) :
    f x = ∑ k : Fin 3, (potentialField M k f x - potentialField M k f (x - Pi.single k 1)) +
      pool (side M 0) f x := by
  have h1 (m : ℕ) : pool (side m 0) f x - pool (side (m + 1) 0) f x =
      ∑ k : Fin 3, (stream (side m k) k f x - stream (side m k) k f (x - Pi.single k 1)) := by
    have h2 (k : Fin 3) : stream (side m k) k f x - stream (side m k) k f (x - Pi.single k 1) =
        pool (side m k) f x - pool (side m (k + 1)) f x := by
      rw [← pool_sub_double (side_pos m k), side_step]
    have h3 : side m 3 = side (m + 1) 0 := by
      funext j
      simp [side, j.isLt]
    simp only [h2, Fin.sum_univ_three]
    rw [← h3]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  have h2 : pool (side 0 0) f x = f x := by
    have h3 : grid (side 0 0) = {0} := by
      ext z
      rw [mem_grid, Finset.mem_singleton]
      constructor
      · intro h
        funext j
        have := h j
        simp only [side, Nat.not_lt_zero, ite_false, pow_zero, Nat.cast_one] at this
        simp only [Pi.zero_apply]
        omega
      · rintro rfl j
        simp [side]
    rw [pool, h3]
    simp [side]
  have h3 := Finset.sum_range_sub' (fun m => pool (side m 0) f x) M
  rw [Finset.sum_congr rfl fun m _ => h1 m, h2, Finset.sum_comm] at h3
  simp only [potentialField, ← Finset.sum_sub_distrib]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
