module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Walked
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The differences of a function at all pairs of points in a box are paid by the
long steps and the unit steps along the three axes in a larger box,
continuity/stem.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open PhaseDiagram

variable {f : Site → ℝ} {c v w : Site} {R n : ℕ}

/-- A displacement along one axis in either direction. -/
theorem sum_axis_le (f : Site → ℝ) (c : Site) (hn : 1 ≤ n) (k : Fin 3) {d : ℤ} (hd : |d| ≤ 2 * R)
    (hw : w ∈ box (2 * R)) (hw' : w + Pi.single k d ∈ box (2 * R)) :
    ∑ x ∈ move c (box R), |f (x + (w + Pi.single k d)) - f (x + w)| ≤
      fare f (move c (box (3 * R))) R n k := by
  rcases le_total 0 d with h | h
  · lift d to ℕ using h
    exact sum_line_le f c hn k (by rw [abs_of_nonneg (Nat.cast_nonneg d)] at hd; omega) hw hw'
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h
    subst hm
    have h1 : w + Pi.single k (-(m:ℤ)) + Pi.single k (m:ℤ) = w := by
      rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
    have h2 := sum_line_le (d := m) f c hn k (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg m)] at hd; omega)
      hw' (h1.symm ▸ hw)
    rw [h1] at h2
    simpa only [abs_sub_comm] using h2

/-- A displacement in a box. -/
theorem sum_shift_le (f : Site → ℝ) (c : Site) (hn : 1 ≤ n) (hv : v ∈ box (2 * R)) :
    ∑ x ∈ move c (box R), |f (x + v) - f x| ≤ ∑ k, fare f (move c (box (3 * R))) R n k := by
  have hb := (Pressure.box_mem_iff ..).mp hv
  have ha (i : Fin 3) : |v i| ≤ 2 * R := by
    have := hb i
    push_cast at this
    exact abs_le.mpr this
  let w1 : Site := 0 + Pi.single 0 (v 0)
  let w2 : Site := w1 + Pi.single 1 (v 1)
  have hw3 : w2 + Pi.single 2 (v 2) = v := by
    funext i
    fin_cases i <;> simp [w1, w2]
  have h0 : (0 : Site) ∈ box (2 * R) := (Pressure.box_mem_iff ..).mpr fun i => by
    rw [Pi.zero_apply]; omega
  have h1 : w1 ∈ box (2 * R) := (Pressure.box_mem_iff ..).mpr fun i => by
    have := hb 0
    fin_cases i <;> simp [w1]
    omega
  have h2 : w2 ∈ box (2 * R) := (Pressure.box_mem_iff ..).mpr fun i => by
    have := hb 0
    have := hb 1
    fin_cases i <;> simp [w1, w2] <;> omega
  have e1 := sum_axis_le f c hn 0 (ha 0) h0 h1
  have e2 := sum_axis_le f c hn 1 (ha 1) h1 h2
  have e3 := sum_axis_le f c hn 2 (ha 2) h2 (hw3.symm ▸ hv)
  rw [Fin.sum_univ_three]
  calc _ ≤ ∑ x ∈ move c (box R), (|f (x + w1) - f (x + 0)| + |f (x + w2) - f (x + w1)| +
        |f (x + v) - f (x + w2)|) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h3 := abs_sub_le (f (x + v)) (f (x + w2)) (f x)
        have h4 := abs_sub_le (f (x + w2)) (f (x + w1)) (f x)
        rw [add_zero]
        linarith only [h3, h4]
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [hw3] at e3
        linarith only [e1, e2, e3]

/-- All pairs of points in a box. -/
theorem sum_pairs_le (f : Site → ℝ) (c : Site) (R : ℕ) (hn : 1 ≤ n) :
    ∑ x ∈ move c (box R), ∑ y ∈ move c (box R), |f x - f y| ≤
      (box (2 * R)).card * ∑ k, fare f (move c (box (3 * R))) R n k := by
  have h1 (x : Site) (hx : x ∈ move c (box R)) : ∑ y ∈ move c (box R), |f x - f y| ≤
      ∑ v ∈ box (2 * R), |f (x + v) - f x| := by
    have h2 : ∑ y ∈ move c (box R), |f x - f y| =
        ∑ v ∈ (move c (box R)).image (· - x), |f (x + v) - f x| := by
      rw [Finset.sum_image fun a _ b _ h => sub_left_injective h]
      exact Finset.sum_congr rfl fun y _ => by rw [add_sub_cancel, abs_sub_comm]
    rw [h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rw [Geometry.mem_move_box] at hx hy
    refine (Pressure.box_mem_iff ..).mpr fun i => ?_
    have h3 := abs_le.mp (hx i)
    have h4 := abs_le.mp (hy i)
    simp only [Pi.sub_apply]
    push_cast
    omega
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun v hv => sum_shift_le f c hn hv

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
