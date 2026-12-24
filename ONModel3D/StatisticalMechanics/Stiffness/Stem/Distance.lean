module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Free
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The free distance at positive amplitudes. It satisfies the triangle
inequality, and a coordinate line costs at most the amplitudes on it and a
constant for each bond, continuity/stem.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

variable {β : ℝ} {a : Site → ℝ} {x y z : Site}

/-- Amplitudes in the half-open unit interval. -/
def IsInner (a : Site → ℝ) : Prop := ∀ x, a x ∈ Set.Ioc (0:ℝ) 1

theorem IsInner.nonneg (ha : IsInner a) (x : Site) : 0 ≤ a x := (ha x).1.le

theorem IsInner.mem (ha : IsInner a) (x : Site) : a x ∈ Set.Icc (0:ℝ) 1 := ⟨(ha x).1.le, (ha x).2⟩

/-- The cost of one bond at unit amplitudes. -/
def bondCost (β : ℝ) : ℝ := -Real.log (Real.tanh β)

theorem tanh_pos (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)

theorem tanh_le_one (β : ℝ) : Real.tanh β ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos β)]
  exact (Real.sinh_lt_cosh β).le

theorem bondCost_nonneg (hβ : 0 < β) : 0 ≤ bondCost β :=
  neg_nonneg.mpr (Real.log_nonpos (tanh_pos hβ).le (tanh_le_one β))

theorem toll_nonneg (ha : IsInner a) (x : Site) : 0 ≤ toll a x :=
  neg_nonneg.mpr (Real.log_nonpos (ha x).1.le (ha x).2)

theorem mul_le_free_step (hβ : 0 ≤ β) (ha : IsInner a) (x : Site) (k : Fin 3) :
    a x * a (x + Pi.single k 1) * Real.tanh β ≤ free β a x (x + Pi.single k 1) :=
  (Color.mul_tanh_le hβ ⟨mul_nonneg (ha.nonneg _) (ha.nonneg _),
    (mul_le_of_le_one_right (ha.nonneg _) (ha _).2).trans (ha _).2⟩).trans
      (tanh_le_free hβ ha.nonneg x k)

theorem line_succ (x : Site) (k : Fin 3) (n : ℕ) :
    x + Pi.single k ((n + 1 : ℕ) : ℤ) = x + Pi.single k (n : ℤ) + Pi.single k 1 := by
  rw [add_assoc, ← Pi.single_add]
  push_cast
  rfl

theorem free_line_pos (hβ : 0 < β) (ha : IsInner a) (x : Site) (k : Fin 3) (n : ℕ) :
    0 < free β a x (x + Pi.single k (n : ℤ)) := by
  induction n with
  | zero => simp [free_self]
  | succ n ih =>
    rw [line_succ]
    refine (mul_pos ih ?_).trans_le (free_mul_le hβ.le ha.nonneg _ _ _)
    exact (mul_pos (mul_pos (ha _).1 (ha _).1) (tanh_pos hβ)).trans_le
      (mul_le_free_step hβ.le ha _ k)

theorem free_axis_pos (hβ : 0 < β) (ha : IsInner a) (x : Site) (k : Fin 3) (d : ℤ) :
    0 < free β a x (x + Pi.single k d) := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · exact free_line_pos hβ ha x k n
  · have h := free_line_pos hβ ha (x + Pi.single k (-(n:ℤ))) k n
    rwa [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero, free_comm] at h

/-- A point is reached along the three axes. -/
theorem axis_decompose (x y : Site) : x + Pi.single 0 (y 0 - x 0) + Pi.single 1 (y 1 - x 1) +
    Pi.single 2 (y 2 - x 2) = y := by
  funext i
  fin_cases i <;> simp

theorem free_pos (hβ : 0 < β) (ha : IsInner a) (x y : Site) : 0 < free β a x y := by
  conv_rhs => rw [← axis_decompose x y]
  have h (x : Site) (k : Fin 3) (d : ℤ) := free_axis_pos hβ ha x k d
  exact (mul_pos ((mul_pos (h _ _ _) (h _ _ _)).trans_le (free_mul_le hβ.le ha.nonneg _ _ _))
    (h _ _ _)).trans_le (free_mul_le hβ.le ha.nonneg _ _ _)

theorem distance_nonneg (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (x y : Site) : 0 ≤ distance β a x y :=
  neg_nonneg.mpr (Real.log_nonpos (free_nonneg hβ ha x y) (free_le_one β a x y))

theorem distance_comm (β : ℝ) (a : Site → ℝ) (x y : Site) :
    distance β a x y = distance β a y x := by rw [distance, free_comm, distance]

theorem distance_self (β : ℝ) (a : Site → ℝ) (x : Site) : distance β a x x = 0 := by
  rw [distance, free_self, Real.log_one, neg_zero]

theorem distance_triangle (hβ : 0 < β) (ha : IsInner a) (x y z : Site) :
    distance β a x z ≤ distance β a x y + distance β a y z := by
  have h1 := free_pos hβ ha x y
  have h2 := free_pos hβ ha y z
  have h := Real.log_le_log (mul_pos h1 h2) (free_mul_le hβ.le ha.nonneg x y z)
  rw [Real.log_mul h1.ne' h2.ne'] at h
  unfold distance
  linarith only [h]

/-- The free distance of neighbours, continuity/stem.md (3). -/
theorem distance_step (hβ : 0 < β) (ha : IsInner a) (x : Site) (k : Fin 3) :
    distance β a x (x + Pi.single k 1) ≤
      bondCost β + toll a x + toll a (x + Pi.single k 1) := by
  have h1 := (ha x).1
  have h2 := (ha (x + Pi.single k 1)).1
  have h3 := tanh_pos hβ
  have h := Real.log_le_log (mul_pos (mul_pos h1 h2) h3) (mul_le_free_step hβ.le ha x k)
  rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne'] at h
  unfold distance bondCost toll
  linarith only [h]

/-- The amplitudes on a segment of a coordinate line. -/
def segment (a : Site → ℝ) (x : Site) (k : Fin 3) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), toll a (x + Pi.single k (j : ℤ))

theorem segment_nonneg (ha : IsInner a) (x : Site) (k : Fin 3) (n : ℕ) : 0 ≤ segment a x k n :=
  Finset.sum_nonneg fun _ _ => toll_nonneg ha _

theorem segment_succ (a : Site → ℝ) (x : Site) (k : Fin 3) (n : ℕ) :
    segment a x k (n + 1) = segment a x k n + toll a (x + Pi.single k ((n + 1 : ℕ) : ℤ)) :=
  Finset.sum_range_succ _ _

/-- The free distance along a coordinate line. -/
theorem distance_line (hβ : 0 < β) (ha : IsInner a) (x : Site) (k : Fin 3) (n : ℕ) :
    distance β a x (x + Pi.single k (n : ℤ)) ≤ bondCost β * n + 2 * segment a x k n := by
  suffices h : distance β a x (x + Pi.single k (n : ℤ)) + toll a (x + Pi.single k (n : ℤ)) ≤
      bondCost β * n + 2 * segment a x k n by
    linarith only [h, toll_nonneg ha (x + Pi.single k (n : ℤ))]
  induction n with
  | zero =>
    simp only [segment, Nat.cast_zero, Pi.single_zero, add_zero, distance_self, zero_add,
      mul_zero, Finset.sum_range_one]
    linarith only [toll_nonneg ha x]
  | succ n ih =>
    have h1 := distance_triangle hβ ha x (x + Pi.single k (n : ℤ))
      (x + Pi.single k ((n + 1 : ℕ) : ℤ))
    have h2 := distance_step hβ ha (x + Pi.single k (n : ℤ)) k
    rw [← line_succ] at h2
    rw [segment_succ]
    push_cast at *
    linarith only [h1, h2, ih]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
