module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Direction
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Convex
public import Mathlib.Data.Fintype.Sum

/-! Two-point kernels with reflection positivity in all planes normal to the
lattice directions. The labels are moved by the linear parts of the
reflections. Translations along a normal then give bounded convex sequences,
and a mixed kernel is controlled by its values on the normal axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

/-- The reflection in the plane of level `k`. -/
def reflect (v : Dir) (k : ℤ) (x : Site) : Site := x - (level v x - k) • vec v

/-- Symmetry, invariance and positivity under reflections, and a bound of the
associated quadratic form on functions of finite support. -/
structure IsPositive {L : Type} (G : L → L → Site → ℝ) (R : Dir → L → L) (A : ℝ) : Prop where
  invol : ∀ v l, R v (R v l) = l
  symm : ∀ l m z, G l m z = G m l (-z)
  mirror : ∀ v l m z, G (R v l) (R v m) (reflect v 0 z) = G l m z
  positive : ∀ v k {ι : Type} [Fintype ι] (c : ι → ℝ) (l : ι → L) (x : ι → Site),
    (∀ i, k + 2 ≤ level v (x i)) →
      0 ≤ ∑ i, ∑ j, c i * c j * G (R v (l i)) (l j) (x j - reflect v k (x i))
  nonneg : 0 ≤ A
  form : ∀ l m (S T : Finset Site) (f g : Site → ℝ),
    |∑ x ∈ S, ∑ y ∈ T, f x * g y * G l m (y - x)| ≤
      A * (Real.sqrt (∑ x ∈ S, f x^2) * Real.sqrt (∑ y ∈ T, g y^2))

namespace IsPositive

variable {L : Type} {G : L → L → Site → ℝ} {R : Dir → L → L} {A : ℝ}

theorem abs_le (h : IsPositive G R A) (l m : L) (z : Site) : |G l m z| ≤ A := by
  have := h.form l m {0} {z} (fun _ => 1) (fun _ => 1)
  simpa using this

theorem reflect_shift (v : Dir) (k : ℤ) (x y : Site) (s r : ℤ) :
    (y + s • vec v) - reflect v k (x + r • vec v) =
      y + (s + r + 2 - k) • vec v - reflect v 2 x := by
  rw [reflect, reflect, level_add, level_smul, level_vec]
  module

/-- The translated quadratic form of a finite combination of labels. -/
def moved (G : L → L → Site → ℝ) (R : Dir → L → L) (v : Dir) {ι : Type} [Fintype ι]
    (c : ι → ℝ) (l : ι → L) (x : ι → Site) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, c i * c j * G (R v (l i)) (l j) (x j + (n : ℤ) • vec v - reflect v 2 (x i))

variable {ι : Type} [Fintype ι] {v : Dir} {c : ι → ℝ} {l : ι → L} {x : ι → Site}

/-- A shift by `n` steps is a reflected square, in a plane of level two or three. -/
theorem exists_shift (n : ℕ) : ∃ (k s : ℤ), (2 * s = n + (k - 2)) ∧ 2 ≤ k ∧ k ≤ 2 * s + 2 ∧ 0 ≤ s := by
  obtain ⟨m,hm⟩ := Nat.even_or_odd' n
  rcases hm with rfl | rfl
  · exact ⟨2, m, by push_cast; ring, le_rfl, by omega, by omega⟩
  · exact ⟨3, m+1, by push_cast; ring, by norm_num, by omega, by omega⟩

theorem moved_nonneg (h : IsPositive G R A) (hx : ∀ i, 4 ≤ level v (x i)) (n : ℕ) :
    0 ≤ moved G R v c l x n := by
  obtain ⟨k,s,h1,h2,h3,h4⟩ := exists_shift n
  have hp := h.positive v k c l (fun i => x i + s • vec v) fun i => by
    rw [level_add, level_smul, level_vec]
    have := hx i
    omega
  simp only [reflect_shift] at hp
  rw [moved]
  have he : s + s + 2 - k = n := by omega
  rwa [he] at hp

theorem moved_convex (h : IsPositive G R A) (hx : ∀ i, 4 ≤ level v (x i)) (n : ℕ) :
    0 ≤ moved G R v c l x n - 2 * moved G R v c l x (n+1) + moved G R v c l x (n+2) := by
  obtain ⟨k,s,h1,h2,h3,h4⟩ := exists_shift n
  have hp := h.positive v k (ι := ι ⊕ ι) (Sum.elim c (-c)) (Sum.elim l l)
    (Sum.elim (fun i => x i + s • vec v) (fun i => x i + (s+1) • vec v)) (by
      rintro (i | i)
      all_goals
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [level_add, level_smul, level_vec]
        have := hx i
        omega)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reflect_shift, Pi.neg_apply,
    Finset.sum_add_distrib] at hp
  have e0 : s + s + 2 - k = (n : ℤ) := by omega
  have e1 : s + 1 + s + 2 - k = ((n+1 : ℕ) : ℤ) := by push_cast; omega
  have e2 : s + (s + 1) + 2 - k = ((n+1 : ℕ) : ℤ) := by push_cast; omega
  have e3 : s + 1 + (s + 1) + 2 - k = ((n+2 : ℕ) : ℤ) := by push_cast; omega
  rw [e0, e1, e2, e3] at hp
  simp only [mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib] at hp
  unfold moved
  linarith only [hp]

/-- The kernel of a label and its mirror image at a multiple of the normal. -/
def axial (G : L → L → Site → ℝ) (R : Dir → L → L) (v : Dir) (l : L) (n : ℕ) : ℝ :=
  G l (R v l) ((n : ℤ) • vec v)

theorem mixed_eq (h : IsPositive G R A) (l m : L) (x : Site) (n : ℕ) (s t : ℝ) :
    moved G R v ![s,t] ![R v l,m] ![(2:ℤ) • vec v,x] n =
      s^2 * axial G R v l (n+2) + 2 * (s * t) * G l m (x + (n:ℤ) • vec v) +
        t^2 * G (R v m) m ((level v x - 2 + n) • vec v) := by
  have h1 : (2:ℤ) • vec v + (n:ℤ) • vec v - reflect v 2 ((2:ℤ) • vec v) =
      ((n+2 : ℕ) : ℤ) • vec v := by
    rw [reflect, level_smul, level_vec]
    push_cast
    module
  have h2 : x + (n:ℤ) • vec v - reflect v 2 ((2:ℤ) • vec v) = x + (n:ℤ) • vec v := by
    rw [reflect, level_smul, level_vec]
    module
  have h3 : G (R v m) (R v l) ((2:ℤ) • vec v + (n:ℤ) • vec v - reflect v 2 x) =
      G l m (x + (n:ℤ) • vec v) := by
    rw [← h.mirror v l m, h.symm (R v m)]
    congr 1
    rw [reflect, reflect, level_add, level_smul, level_vec]
    module
  have h4 : x + (n:ℤ) • vec v - reflect v 2 x = (level v x - 2 + n) • vec v := by
    rw [reflect]
    module
  rw [moved]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h.invol]
  rw [h1, h2, h3, h4, axial]
  ring

/-- The basic comparison with the axis, for a site `x` close to the plane. -/
theorem mixed_le (h : IsPositive G R A) (l m : L) {x : Site} {q : ℕ} (hx : level v x = q + 2)
    (hq : 2 ≤ q) (n : ℕ) :
    G l m (x + (n:ℤ) • vec v)^2 ≤ axial G R v l (n+2) * axial G R v (R v m) (q+n) ∧
      (G l m (x + (n:ℤ) • vec v) - G l m (x + ((n+1 : ℕ):ℤ) • vec v))^2 ≤
        (axial G R v l (n+2) - axial G R v l (n+1+2)) *
          (axial G R v (R v m) (q+n) - axial G R v (R v m) (q+(n+1))) := by
  have hl : ∀ i, 4 ≤ level v ((![(2:ℤ) • vec v,x] : Fin 2 → Site) i) := by
    intro i
    fin_cases i
    · change 4 ≤ level v ((2:ℤ) • vec v)
      rw [level_smul, level_vec]
      norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hx]
      omega
  have he (s t : ℝ) (n : ℕ) := h.mixed_eq (v := v) l m x n s t
  have hb (n : ℕ) : G (R v m) m ((level v x - 2 + n) • vec v) = axial G R v (R v m) (q+n) := by
    rw [axial, h.invol, hx]
    congr 2
    push_cast
    ring
  simp only [hb] at he
  refine mixed_bound (a := fun n => axial G R v l (n+2)) (b := fun n => axial G R v (R v m) (q+n))
    (m := fun n => G l m (x + (n:ℤ) • vec v)) (fun s t => ?_) (fun s t n => ?_) (fun s t n => ?_) n
  · refine ⟨s^2 * A + |2 * (s * t)| * A + t^2 * A, fun n => (abs_add_three _ _ _).trans ?_⟩
    rw [abs_mul, abs_mul, abs_mul (t^2), abs_of_nonneg (sq_nonneg s), abs_of_nonneg (sq_nonneg t)]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h.abs_le _ _ _) (sq_nonneg s))
      (mul_le_mul_of_nonneg_left (h.abs_le _ _ _) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (h.abs_le _ _ _) (sq_nonneg t))
  · rw [← he]
    exact h.moved_nonneg hl n
  · rw [← he, ← he, ← he]
    exact h.moved_convex hl n

end IsPositive

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
