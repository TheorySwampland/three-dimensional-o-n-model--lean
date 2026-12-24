module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Limit
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The differences of a function at all pairs of points in a box. A displacement
is a sum of long steps and of few unit steps along the axes, and every step is
paid once for each starting point in a larger box, continuity/stem.md
section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open PhaseDiagram

variable {f : Site → ℝ} {c v w : Site} {R n : ℕ}

/-- The change of a function by a displacement, summed over a set. -/
def sweep (f : Site → ℝ) (A : Finset Site) (v : Site) : ℝ := ∑ x ∈ A, |f (x + v) - f x|

theorem sweep_nonneg (f : Site → ℝ) (A : Finset Site) (v : Site) : 0 ≤ sweep f A v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- A step which starts at a displaced point is a step in the larger box. -/
theorem sum_displaced_le (f : Site → ℝ) (c v : Site) (hw : w ∈ box (2 * R)) :
    ∑ x ∈ move c (box R), |f (x + w + v) - f (x + w)| ≤ sweep f (move c (box (3 * R))) v := by
  rw [← Finset.sum_image (s := move c (box R)) (g := fun x => x + w)
    (f := fun y => |f (y + v) - f y|) fun a _ b _ h => add_right_cancel h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => abs_nonneg _
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [Geometry.mem_move_box] at hx ⊢
  rw [Pressure.box_mem_iff] at hw
  intro i
  have h1 := abs_le.mp (hx i)
  have h2 := hw i
  rw [Pi.add_apply, abs_le]
  push_cast at h2 ⊢
  omega

/-- Repeated steps. -/
theorem sum_repeated_le (f : Site → ℝ) (c v : Site) (q : ℕ)
    (hw : ∀ i < q, w + i • v ∈ box (2 * R)) :
    ∑ x ∈ move c (box R), |f (x + w + q • v) - f (x + w)| ≤
      q * sweep f (move c (box (3 * R))) v := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 := ih fun i hi => hw i (hi.trans (Nat.lt_succ_self q))
    have h2 := sum_displaced_le f c v (hw q (Nat.lt_succ_self q))
    calc _ ≤ ∑ x ∈ move c (box R), (|f (x + (w + q • v) + v) - f (x + (w + q • v))| +
          |f (x + w + q • v) - f (x + w)|) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [show x + w + (q + 1) • v = x + (w + q • v) + v by rw [succ_nsmul]; abel,
            show x + w + q • v = x + (w + q • v) by abel]
          exact abs_sub_le _ _ _
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Nat.cast_succ]
          linarith only [h1, h2]

/-- The cost of a displacement of length at most 2 R along one axis. -/
def fare (f : Site → ℝ) (A : Finset Site) (R n : ℕ) (k : Fin 3) : ℝ :=
  (2 * R : ℝ) / n * sweep f A (Pi.single k (n : ℤ)) + n * sweep f A (Pi.single k 1)

theorem fare_nonneg (f : Site → ℝ) (A : Finset Site) (R n : ℕ) (k : Fin 3) : 0 ≤ fare f A R n k :=
  add_nonneg (mul_nonneg (by positivity) (sweep_nonneg _ _ _))
    (mul_nonneg (Nat.cast_nonneg _) (sweep_nonneg _ _ _))

theorem nsmul_single (i : ℕ) (k : Fin 3) (n : ℤ) :
    i • (Pi.single k n : Site) = Pi.single k ((i : ℤ) * n) := by
  rw [← Pi.single_smul, nsmul_eq_mul]

/-- Points between two points of a box on a line. -/
theorem mem_box_between {k : Fin 3} {d j : ℕ} {M : ℕ} (hw : w ∈ box M)
    (hd : w + Pi.single k (d : ℤ) ∈ box M) (hj : j ≤ d) : w + Pi.single k (j : ℤ) ∈ box M := by
  rw [Pressure.box_mem_iff] at hw hd ⊢
  intro i
  have h1 := hw i
  have h2 := hd i
  by_cases hi : i = k
  · subst hi
    simp only [Pi.add_apply, Pi.single_eq_same] at h2 ⊢
    omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero] at h2 ⊢
    exact h2

theorem sum_line_le (f : Site → ℝ) (c : Site) (hn : 1 ≤ n) (k : Fin 3) {d : ℕ} (hd : d ≤ 2 * R)
    (hw : w ∈ box (2 * R)) (hw' : w + Pi.single k (d : ℤ) ∈ box (2 * R)) :
    ∑ x ∈ move c (box R), |f (x + (w + Pi.single k (d : ℤ))) - f (x + w)| ≤
      fare f (move c (box (3 * R))) R n k := by
  let A := move c (box (3 * R))
  have h1 := sum_repeated_le (w := w) (R := R) f c (Pi.single k (n : ℤ)) (d / n) fun i hi => by
    rw [nsmul_single, ← Nat.cast_mul]
    exact mem_box_between hw hw' ((Nat.mul_le_mul_right n hi.le).trans (Nat.div_mul_le_self d n))
  have h2 := sum_repeated_le (w := w + Pi.single k (((d / n * n : ℕ)) : ℤ)) (R := R) f c
    (Pi.single k 1) (d % n) fun i hi => by
      rw [nsmul_single, mul_one, add_assoc, ← Pi.single_add, ← Nat.cast_add]
      refine mem_box_between hw hw' ?_
      have := Nat.div_add_mod' d n
      omega
  have h3 : (d / n * n : ℕ) + d % n = d := Nat.div_add_mod' d n
  have h4 : ((d / n : ℕ) : ℝ) ≤ 2 * R / n := Nat.cast_div_le.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hd) (Nat.cast_nonneg n))
  have h5 : ((d % n : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.mod_lt d hn).le
  calc _ ≤ ∑ x ∈ move c (box R),
        (|f (x + (w + Pi.single k (((d / n * n : ℕ)) : ℤ)) + (d % n) • Pi.single k 1) -
          f (x + (w + Pi.single k (((d / n * n : ℕ)) : ℤ)))| +
            |f (x + w + (d / n) • Pi.single k (n : ℤ)) - f (x + w)|) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [nsmul_single, nsmul_single, mul_one, ← Nat.cast_mul,
          show x + (w + Pi.single k (((d / n * n : ℕ)) : ℤ)) + Pi.single k ((d % n : ℕ) : ℤ) =
            x + (w + Pi.single k (d : ℤ)) by
              rw [add_assoc, add_assoc, ← Pi.single_add, ← Nat.cast_add, h3],
          show x + w + Pi.single k ((d / n * n : ℕ) : ℤ) =
            x + (w + Pi.single k ((d / n * n : ℕ) : ℤ)) from add_assoc _ _ _]
        exact abs_sub_le _ _ _
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, fare]
        have h6 := mul_le_mul_of_nonneg_right h4 (sweep_nonneg f A (Pi.single k (n : ℤ)))
        have h7 := mul_le_mul_of_nonneg_right h5 (sweep_nonneg f A (Pi.single k 1))
        linarith only [h1, h2, h6, h7]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
