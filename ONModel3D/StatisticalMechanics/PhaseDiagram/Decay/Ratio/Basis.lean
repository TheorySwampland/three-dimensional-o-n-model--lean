module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-! Orthogonalization in the order of the indices, for a form that is positive
on a sequence of vectors, non-gaussianity/summable/triangle.md. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An orthonormal sequence for `A` that spans each initial piece of `ξ`. -/
structure Ordered (A : LinearMap.BilinForm ℝ E) (ξ : ℕ → E) (n : ℕ) (e : ℕ → E) : Prop where
  mem : ∀ i < n, e i ∈ Submodule.span ℝ (ξ '' Set.Iic i)
  unit : ∀ i < n, ∀ j < n, A (e i) (e j) = if i = j then 1 else 0
  lower : ∀ i < n, ∀ j < i, A (e i) (ξ j) = 0
  expand : ∀ j < n, ξ j = ∑ i ∈ range n, A (e i) (ξ j) • e i

theorem exists_ordered (A : LinearMap.BilinForm ℝ E) (hs : A.IsSymm) (ξ : ℕ → E) (n : ℕ)
    (hp : ∀ m < n, ∀ x ∈ Submodule.span ℝ (ξ '' Set.Iio m), 0 < A (ξ m - x) (ξ m - x)) :
    ∃ e, Ordered A ξ n e := by
  induction n with
  | zero => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih fun m hm => hp m (by omega)
    set x := ∑ i ∈ range n, A (e i) (ξ n) • e i with hx
    have hxm : x ∈ Submodule.span ℝ (ξ '' Set.Iio n) :=
      Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.span_mono (Set.image_mono fun j hj =>
          lt_of_le_of_lt hj (mem_range.mp hi)) (he.mem i (mem_range.mp hi)))
    have hq := hp n (by omega) x hxm
    set r := ξ n - x with hr
    set q := A r r with hqd
    have hsq := Real.sqrt_pos.mpr hq
    have hre (i : ℕ) (hi : i < n) : A (e i) r = 0 := by
      rw [hr, map_sub, hx, map_sum, sum_eq_single i]
      · rw [map_smul, he.unit i hi i hi]; simp
      · intro j hj hji
        rw [map_smul, he.unit i hi j (mem_range.mp hj), ite_eq_right hji.symm, smul_zero]
      · intro h; exact absurd (mem_range.mpr hi) h
    have hrx (j : ℕ) (hj : j < n) : A r (ξ j) = 0 := by
      rw [he.expand j hj, map_sum]
      exact sum_eq_zero fun i hi => by
        rw [map_smul, hs.eq r (e i), hre i (mem_range.mp hi), smul_zero]
    have hrn : A r (ξ n) = q := by
      have : ξ n = r + x := by rw [hr]; abel
      rw [this, map_add, hx, map_sum, sum_eq_zero, add_zero]
      intro i hi
      rw [map_smul, hs.eq r (e i), hre i (mem_range.mp hi), smul_zero]
    let e' : ℕ → E := fun i => if i < n then e i else (√q)⁻¹ • r
    have h1 (i : ℕ) (hi : i < n) : e' i = e i := ite_eq_left hi
    have h2 : e' n = (√q)⁻¹ • r := ite_eq_right (lt_irrefl n)
    refine ⟨e', ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [h1 i hi]; exact he.mem i hi
      · rw [h2]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩) ?_)
        exact Submodule.span_mono (Set.image_mono fun j hj => Set.mem_Iic.mpr (le_of_lt hj)) hxm
    · intro i hi j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [h1 i hi, h1 j hj]; exact he.unit i hi j hj
      · rw [h1 i hi, h2, map_smul, hre i hi, smul_zero, ite_eq_right hi.ne]
      · rw [h1 j hj, h2, hs.eq, map_smul, hre j hj, smul_zero, ite_eq_right hj.ne']
      · rw [h2, map_smul, map_smul, LinearMap.smul_apply, ← hqd, ite_eq_left rfl, smul_smul,
          smul_eq_mul]
        have := Real.mul_self_sqrt hq.le
        field_simp
        rw [sq, this]
    · intro i hi j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [h1 i hi]; exact he.lower i hi j hj
      · rw [h2, map_smul, LinearMap.smul_apply, hrx j hj, smul_zero]
    · intro j hj
      have hc : ∑ i ∈ range n, A (e' i) (ξ j) • e' i = ∑ i ∈ range n, A (e i) (ξ j) • e i :=
        sum_congr rfl fun i hi => by rw [h1 i (mem_range.mp hi)]
      rw [sum_range_succ, hc, h2, map_smul, LinearMap.smul_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [hrx j hj, smul_zero, zero_smul, add_zero]
        exact he.expand j hj
      · rw [hrn, smul_smul, ← hx]
        have : (√q)⁻¹ • q * (√q)⁻¹ = 1 := by
          have := Real.mul_self_sqrt hq.le
          rw [smul_eq_mul]
          field_simp
          rw [sq, this]
        rw [this, one_smul, hr]
        abel

/-- The Parseval identity on the span of the sequence. -/
theorem Ordered.parseval {A : LinearMap.BilinForm ℝ E} {ξ e : ℕ → E} {n : ℕ}
    (he : Ordered A ξ n e) (v : ℕ → ℝ) :
    A (∑ j ∈ range n, v j • ξ j) (∑ j ∈ range n, v j • ξ j) =
      ∑ i ∈ range n, (∑ j ∈ range n, A (e i) (ξ j) * v j) ^ 2 := by
  have hx : ∑ j ∈ range n, v j • ξ j =
      ∑ i ∈ range n, (∑ j ∈ range n, A (e i) (ξ j) * v j) • e i := by
    simp only [sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    conv_lhs => rw [he.expand j (mem_range.mp hj), smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  rw [hx]
  have key (c : ℕ → ℝ) : A (∑ i ∈ range n, c i • e i) (∑ i ∈ range n, c i • e i) =
      ∑ i ∈ range n, c i ^ 2 := by
    rw [map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [map_smul, map_sum, LinearMap.sum_apply, sum_eq_single i]
    · rw [map_smul, LinearMap.smul_apply, he.unit i (mem_range.mp hi) i (mem_range.mp hi)]
      simp [sq]
    · intro j hj hji
      rw [map_smul, LinearMap.smul_apply, he.unit j (mem_range.mp hj) i (mem_range.mp hi),
        ite_eq_right hji, smul_zero]
    · intro h; exact absurd hi h
  exact key _

/-- The square of one vector. -/
theorem Ordered.diagonal {A : LinearMap.BilinForm ℝ E} {ξ e : ℕ → E} {n : ℕ}
    (he : Ordered A ξ n e) {j : ℕ} (hj : j < n) :
    A (ξ j) (ξ j) = ∑ i ∈ range n, A (e i) (ξ j) ^ 2 := by
  have := he.parseval (fun k => if k = j then 1 else 0)
  simpa [ite_smul, mem_range.mpr hj, hj] using this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
