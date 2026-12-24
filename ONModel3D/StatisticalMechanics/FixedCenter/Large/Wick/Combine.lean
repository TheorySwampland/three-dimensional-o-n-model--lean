module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Gaussian
import Mathlib.Tactic

/-! Linear combinations of open paths, the parity of the sign average and the
quartic average in a nonnegative and a signed form,
uniform-phase-diagram/center/sign.md, lines 38–56. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ}

/-- Linear combinations of solutions of the path equation. -/
theorem path_combination {α : Type*} [Fintype α] (w : α → ℝ) {φ s : α → V → (V → ℝ) → ℝ}
    (hφ : ∀ k i, Continuous (φ k i)) (hs : ∀ k i, Continuous (s k i))
    (h : ∀ k i, φ k i = sweep i fun r => s k i r + ∑ y, J i y * φ k y r) (i : V) :
    (fun r => ∑ k, w k * φ k i r) =
      sweep i fun r => ∑ k, w k * s k i r + ∑ y, J i y * ∑ k, w k * φ k y r := by
  have hc (k) : Continuous fun r => s k i r + ∑ y, J i y * φ k y r :=
    (hs k i).add (continuous_finsetSum _ fun y _ => continuous_const.mul (hφ k y))
  have e : (fun r => ∑ k, w k * s k i r + ∑ y, J i y * ∑ k, w k * φ k y r) =
      fun r => ∑ k, w k * (s k i r + ∑ y, J i y * φ k y r) := by
    funext r
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun y _ => by ring
  have hc' (k) : Continuous fun r => w k * (s k i r + ∑ y, J i y * φ k y r) :=
    continuous_const.mul (hc k)
  rw [e, sweep_sum i univ hc']
  funext r
  refine sum_congr rfl fun k _ => ?_
  rw [sweep_const_mul, ← h k i]

/-- The two-point path from `y` to the vector `a`. -/
def single (J : V → V → ℝ) (a : V → ℝ) (y : V) (r : V → ℝ) : ℝ := ∑ k, a k * pair J y k r

/-- The path from `y` to `a` together with half the square of the form of `v`. -/
def paired (J : V → V → ℝ) (a v : V → ℝ) (y : V) (r : V → ℝ) : ℝ :=
  ∑ p : V × V × V, a p.1 * (v p.2.1 * v p.2.2 / 2) * four J y p.1 p.2.1 p.2.2 r

theorem average_quadratic (a b : V → ℝ) (r : V → ℝ) :
    average J (fun ξ => linear a ξ * linear b ξ) r = ∑ i, ∑ k, a i * b k * pair J i k r := by
  have h : (fun ξ : V → ℝ => linear a ξ * linear b ξ) =
      fun ξ => ∑ i, ∑ k, a i * b k * (ξ i * ξ k) := by
    funext ξ
    rw [linear, linear, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [h, average_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [average_sum]
  exact sum_congr rfl fun k _ => average_const_mul _ _ r

theorem single_eq (hJ : ∀ x y, J x y = J y x) (a : V → ℝ) (i : V) :
    single J a i = sweep i fun r => a i * partition J r + ∑ y, J i y * single J a y r := by
  have h := path_combination (J := J) a (φ := fun k i => pair J i k)
    (s := fun k i r => if i = k then partition J r else 0) (fun k i => continuous_pair i k)
    (fun k i => by
      by_cases h : i = k
      · simpa [h] using continuous_partition
      · simpa [h] using (continuous_const : Continuous fun _ : V → ℝ => (0:ℝ)))
    (fun k i => pair_eq hJ i k) i
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true] at h
  exact h

theorem paired_eq (a v : V → ℝ) (i : V) :
    paired J a v i = sweep i fun r => a i * average J (fun ξ => linear v ξ ^ 2 / 2) r +
      ∑ y, J i y * paired J a v y r := by
  have h := path_combination (J := J) (fun p : V × V × V => a p.1 * (v p.2.1 * v p.2.2 / 2))
    (φ := fun p i => four J i p.1 p.2.1 p.2.2)
    (s := fun p i r => if i = p.1 then pair J p.2.1 p.2.2 r else 0)
    (fun p i => continuous_four i _ _ _)
    (fun p i => by
      by_cases h : i = p.1
      · simpa [h] using continuous_pair p.2.1 p.2.2
      · simpa [h] using (continuous_const : Continuous fun _ : V → ℝ => (0:ℝ)))
    (fun p i => four_eq i p.1 p.2.1 p.2.2) i
  have e (r : V → ℝ) : ∑ p : V × V × V, a p.1 * (v p.2.1 * v p.2.2 / 2) *
      (if i = p.1 then pair J p.2.1 p.2.2 r else 0) =
        a i * average J (fun ξ => linear v ξ ^ 2 / 2) r := by
    have h1 : average J (fun ξ => linear v ξ ^ 2 / 2) r =
        ∑ j, ∑ l, v j * v l / 2 * pair J j l r := by
      have h2 : (fun ξ : V → ℝ => linear v ξ ^ 2 / 2) =
          fun ξ => 1 / 2 * (linear v ξ * linear v ξ) := by
        funext ξ
        ring
      rw [h2, average_const_mul, average_quadratic, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    rw [h1, Fintype.sum_prod_type, sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp),
      Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [ite_true]
    ring
  simp only [e] at h
  exact h

/-- The average of an odd function vanishes. -/
theorem average_odd {f : (V → ℝ) → ℝ} (h : ∀ ξ, f (-ξ) = -f ξ) (r : V → ℝ) : average J f r = 0 := by
  have hs (s : V → ℤˣ) : signed (-s) r = -signed s r := by
    funext x
    simp [signed]
  have he (ξ : V → ℝ) : energy J (-ξ) = energy J ξ := by simp [energy]
  have h1 := Equiv.sum_comp (Equiv.neg (V → ℤˣ))
    fun s => f (signed s r) * Real.exp (energy J (signed s r))
  simp only [Equiv.neg_apply, hs, h, he, neg_mul, sum_neg_distrib] at h1
  rw [average, show ∑ s : V → ℤˣ, f (signed s r) * Real.exp (energy J (signed s r)) = 0 by
    linarith only [h1], zero_div]

omit [DecidableEq V] in
private theorem sum_four_comm (g : V → V → V → V → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, g i j k l = ∑ k, ∑ l, ∑ i, ∑ j, g i j k l := by
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, g i j k l = ∑ p : V × V, ∑ q : V × V, g p.1 p.2 q.1 q.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, sum_comm]
  simp only [Fintype.sum_prod_type]

/-- The quadratic form of the numerator of `split`. -/
def crossing (J : V → V → ℝ) (a v r : V → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, v i * v j * (a k * a l) * four J i k j l r

/-- The quartic average is the sum of its three connections. -/
theorem average_quartic (hJ : ∀ x y, J x y = J y x) (a v r : V → ℝ) :
    average J (fun ξ => linear a ξ * (linear a ξ * linear v ξ ^ 2)) r =
      2 * ∑ y, a y * paired J a v y r + 2 * crossing J a v r := by
  have h : (fun ξ : V → ℝ => linear a ξ * (linear a ξ * linear v ξ ^ 2)) =
      fun ξ => ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * (v k * v l) * (ξ i * (ξ j * (ξ k * ξ l))) := by
    funext ξ
    have e : linear a ξ * (linear a ξ * linear v ξ ^ 2) =
        (linear a ξ * linear a ξ) * (linear v ξ * linear v ξ) := by ring
    rw [e]
    simp only [linear, sum_mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have hrev (i k j l : V) : four J i k j l = four J k i j l := by
    rw [four_swap hJ i k j l, four_comm_right j l i k, four_swap hJ j l k i]
  have h1 : average J (fun ξ => linear a ξ * (linear a ξ * linear v ξ ^ 2)) r =
      ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * (v k * v l) *
        (four J i j k l r + four J i k j l r + four J i l j k r) := by
    rw [h, average_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [average_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [average_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [average_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [average_const_mul, average_four hJ]
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * (v k * v l) * four J i k j l r = crossing J a v r := by
    rw [sum_four_comm, crossing]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => ?_
    rw [hrev i k j l, four_swap hJ k i j l, hrev j l k i, four_swap hJ l j k i]
    ring
  have h3 : ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * (v k * v l) * four J i l j k r = crossing J a v r := by
    rw [← h2]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
  have h4 : ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * (v k * v l) * four J i j k l r =
      2 * ∑ y, a y * paired J a v y r := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [paired, Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [h1]
  simp only [mul_add, sum_add_distrib]
  rw [h2, h3, h4]
  ring

theorem crossing_eq (a v r : V → ℝ) : crossing J a v r =
    ∑ i, ∑ j, v i * v j * ∑ k, ∑ l, a k * a l * four J i k j l r := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
