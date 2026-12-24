module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Layer
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The transverse response between one end of a layered graph and its field
legs. Beyond the layer `k` the total weight is of order `1/k`, since the
other legs may be removed. In a field of strength at least `h` the second
moment of the distance is therefore of order `1/h` per unit area. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open LeeYang

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {ℓ : I → ℕ} {n : ℕ} {β A h : ℝ} {q : I → ℝ}


/-- The field which fixes the first layer to its end. -/
def edgeField (ℓ : I → ℕ) (β : ℝ) (x : I) : ℝ := if ℓ x = 1 then β else 0

/-- The response of a site to the first layer. -/
def response (i j : Fin N) (u v : E → I) (J : E → ℝ) (ℓ : I → ℕ) (β : ℝ) (q : I → ℝ) (x : I) : ℝ :=
  ∑ m, edgeField ℓ β m * kernel i j u v J (fun z => edgeField ℓ β z + q z) x m

/-- The total weight of the legs from the layer `k` on. -/
def beyond (i j : Fin N) (u v : E → I) (J : E → ℝ) (ℓ : I → ℕ) (β : ℝ) (q : I → ℝ) (k : ℕ) : ℝ :=
  ∑ x, if k ≤ ℓ x then q x * response i j u v J ℓ β q x else 0

omit [Fintype I] in
theorem edgeField_nonneg (hβ : 0 ≤ β) (x : I) : 0 ≤ edgeField ℓ β x := by
  unfold edgeField
  split_ifs
  exacts [hβ, le_rfl]

theorem response_nonneg (hij : i ≠ j) (hL : Layered u v J ℓ n β A) (x : I) :
    0 ≤ response i j u v J ℓ β q x :=
  Finset.sum_nonneg fun m _ => mul_nonneg (edgeField_nonneg hL.strength m)
    (kernel_nonneg hij hL.coupling x m)

theorem sum_edgeField (hL : Layered u v J ℓ n β A) : ∑ m, edgeField ℓ β m ≤ β * A := by
  simp only [edgeField, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hL.size 1) hL.strength

theorem beyond_le (h2 : 2 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hL : Layered u v J ℓ n β A)
    (hq : ∀ x, 0 ≤ q x) {k : ℕ} (hk : 1 ≤ k) :
    k * beyond i j u v J ℓ β q k ≤ 2 * (β * A) := by
  have hA : 0 ≤ β * A := mul_nonneg hL.strength hL.area
  let f := edgeField ℓ β
  have hf := edgeField_nonneg (ℓ := ℓ) hL.strength
  rcases hk.lt_or_eq with hk | rfl
  · let g (x : I) : ℝ := if k ≤ ℓ x then q x else 0
    have hg (x : I) : 0 ≤ g x := by
      simp only [g]
      split_ifs
      exacts [hq x, le_rfl]
    have hgq (x : I) : g x ≤ q x := by
      simp only [g]
      split_ifs
      exacts [le_rfl, hq x]
    have h1 : beyond i j u v J ℓ β q k ≤
        ∑ x, ∑ y, f x * g y * kernel i j u v J (fun z => f z + g z) x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 : (if k ≤ ℓ x then q x * response i j u v J ℓ β q x else 0) =
          g x * response i j u v J ℓ β q x := by
        simp only [g]
        split_ifs
        exacts [rfl, (zero_mul _).symm]
      rw [h3, response, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      have h5 := kernel_anti (u := u) (v := v) h2 h4 hij hL.coupling
        (h := fun z => f z + g z) (h' := fun z => f z + q z)
        (fun z => add_nonneg (hf z) (hg z)) (fun z => add_le_add le_rfl (hgq z)) m x
      rw [kernel_comm (h := fun z => edgeField ℓ β z + q z) x m]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (hf m)) (hg x)).trans_eq ?_
      ring
    have hk1 : (0:ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h6 := kernel_capacity (N := N) (u := u) (v := v) (f := f) (g := g) (r := ramp ℓ k)
      hij hL.coupling (fun x => by
        by_cases hx : ℓ x = 1
        · rw [ramp, hx, div_self hk1.ne', one_mul]
        · simp [f, edgeField, hx]) (fun x => by
        by_cases hx : k ≤ ℓ x
        · rw [ramp, Nat.sub_eq_zero_of_le hx, Nat.cast_zero, zero_div, zero_mul]
        · simp [g, hx])
    exact (mul_le_mul_of_nonneg_left (h1.trans h6) (Nat.cast_nonneg k)).trans (hL.ramp_cost hk)
  · have h1 : beyond i j u v J ℓ β q 1 ≤ β * A := by
      have h3 : beyond i j u v J ℓ β q 1 ≤
          ∑ x, (f x + q x) * response i j u v J ℓ β q x := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [ite_eq_left (hL.range x).1]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hf x)) (response_nonneg hij hL x)
      refine h3.trans (le_trans ?_ (sum_edgeField hL))
      simp only [response, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun m _ => ?_
      have h5 := mul_le_mul_of_nonneg_left (kernel_row_le_one (u := u) (v := v) (J := J)
        (h := fun z => f z + q z) hij m) (hf m)
      rw [mul_one, Finset.mul_sum] at h5
      refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) h5
      rw [kernel_comm (h := fun z => edgeField ℓ β z + q z) x m]
      ring
    rw [Nat.cast_one, one_mul]
    linarith only [h1, hA]

/-- The local rotation identity summed over the first layer. -/
theorem response_row (hij : i ≠ j) (hL : Layered u v J ℓ n β A) {f F : ℕ → ℝ}
    (hf : ∀ r, 0 ≤ f r) (hf1 : f 1 = 0) (hF : ∀ r, |f (r+1) - f r| ≤ F r)
    (hF' : ∀ r, |f (r+1) - f r| ≤ F (r+1)) :
    ∑ x, f (ℓ x) * ((edgeField ℓ β x + q x) * response i j u v J ℓ β q x) ≤
      2 * β * ∑ x, F (ℓ x) * response i j u v J ℓ β q x := by
  let U := response i j u v J ℓ β q
  let w (z : I) := edgeField ℓ β z + q z
  have hU := response_nonneg (q := q) hij hL
  have hs := edgeField_nonneg (ℓ := ℓ) hL.strength
  have hF0 (r : ℕ) : 0 ≤ F r := (abs_nonneg _).trans (hF r)
  have h1 : ∑ x, f (ℓ x) * (w x * U x) ≤ ∑ e, J e * |f (ℓ (u e)) - f (ℓ (v e))| *
      (U (u e) + U (v e)) := by
    have h2 (m : I) := mul_le_mul_of_nonneg_left (kernel_row (u := u) (v := v) (J := J) (h := w)
      (f := fun x => f (ℓ x)) hij hL.coupling (fun x => hf _) m) (hs m)
    have h3 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => h2 m
    have h4 (m : I) : edgeField ℓ β m * f (ℓ m) = 0 := by
      by_cases hm : ℓ m = 1
      · rw [hm, hf1, mul_zero]
      · simp [edgeField, hm]
    simp only [mul_add, h4, zero_add, Finset.mul_sum] at h3
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := E))] at h3
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [U, response, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp only [U, response]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
  refine h1.trans (le_trans (Finset.sum_le_sum fun e _ => ?_)
    (hL.degree (fun x => F (ℓ x) * U x) fun x => mul_nonneg (hF0 _) (hU x)))
  by_cases h5 : ℓ (u e) = ℓ (v e)
  · simp [h5]
  · have h6 : |f (ℓ (u e)) - f (ℓ (v e))| ≤ F (ℓ (u e)) ∧
        |f (ℓ (u e)) - f (ℓ (v e))| ≤ F (ℓ (v e)) := by
      have h7 := hL.step e
      rcases (show ℓ (u e) = ℓ (v e) + 1 ∨ ℓ (v e) = ℓ (u e) + 1 by omega) with h | h
      · rw [h]
        exact ⟨hF' _, hF _⟩
      · rw [h, abs_sub_comm]
        exact ⟨hF _, hF' _⟩
    rw [ite_eq_right h5, mul_assoc, mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h6.1 (hU _))
      (mul_le_mul_of_nonneg_right h6.2 (hU _))) (hL.coupling e)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
