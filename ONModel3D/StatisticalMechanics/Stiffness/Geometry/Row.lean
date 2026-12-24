module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Cube
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Sums of a bond function along the coordinate lines of a cube. They control
the oscillation of a function along each line, and their average over the cube
is a sum over interior bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a x y : Site} {n : ℕ} {i j : Fin 3} {S : LatticeBond → ℝ} {u : Site → ℝ}

/-- The sum over the interior bonds of one coordinate line. -/
def row (a : Site) (n : ℕ) (S : LatticeBond → ℝ) (i : Fin 3) (x : Site) : ℝ :=
  ∑ t ∈ Finset.Ico (a i) (a i + n), if target (Function.update x i t, i) ∈ cube a n then
    S (Function.update x i t, i) else 0

theorem row_nonneg (hS : ∀ e, 0 ≤ S e) (i : Fin 3) (x : Site) : 0 ≤ row a n S i x :=
  Finset.sum_nonneg fun t _ => by
    split
    · exact hS _
    · exact le_rfl

theorem row_update (x : Site) (s : ℤ) : row a n S i (Function.update x i s) = row a n S i x := by
  simp only [row, Function.update_idem]

/-- A line sum only reads the other two coordinates. -/
theorem row_congr (h : ∀ j, j ≠ i → x j = y j) : row a n S i x = row a n S i y := by
  have : y = Function.update x i (y i) := by
    ext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj, h j hj]
  rw [this, row_update]

theorem sum_bondsIn (Q : Finset Site) (S : LatticeBond → ℝ) :
    ∑ e ∈ bondsIn Q, S e = ∑ i : Fin 3, ∑ x ∈ Q, if target (x,i) ∈ Q then S (x,i) else 0 := by
  rw [bondsIn, Finset.sum_filter, Finset.sum_product_right]

theorem sum_row (a : Site) (n : ℕ) (S : LatticeBond → ℝ) (i : Fin 3) :
    ∑ x ∈ cube a n, row a n S i x =
      n * ∑ x ∈ cube a n, if target (x,i) ∈ cube a n then S (x,i) else 0 :=
  sum_update (fun x => if target (x,i) ∈ cube a n then S (x,i) else 0) i

theorem sum_row_le (hS : ∀ e, 0 ≤ S e) (i : Fin 3) :
    ∑ x ∈ cube a n, row a n S i x ≤ n * ∑ e ∈ bondsIn (cube a n), S e := by
  rw [sum_row, sum_bondsIn]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  exact Finset.single_le_sum (f := fun i => ∑ x ∈ cube a n,
    if target (x,i) ∈ cube a n then S (x,i) else 0)
    (fun i _ => Finset.sum_nonneg fun x _ => by split; exacts [hS _, le_rfl]) (Finset.mem_univ i)

theorem sum_rows (a : Site) (n : ℕ) (S : LatticeBond → ℝ) :
    ∑ i : Fin 3, ∑ x ∈ cube a n, row a n S i x = n * ∑ e ∈ bondsIn (cube a n), S e := by
  rw [sum_bondsIn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => sum_row a n S i

private theorem telescope (h : ℤ → ℝ) {r s : ℤ} (hrs : r ≤ s) :
    |h s - h r| ≤ ∑ t ∈ Finset.Ico r s, |h (t+1) - h t| := by
  obtain ⟨m, rfl⟩ := Int.le.dest hrs
  clear hrs
  induction m with
  | zero => simp
  | succ m ih =>
    have hi : Finset.Ico r (r+(m+1:ℕ)) = insert (r+m) (Finset.Ico r (r+m)) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have he : r + ((m+1:ℕ):ℤ) = r + m + 1 := by omega
    rw [hi, Finset.sum_insert (by simp), he]
    have := abs_sub_le (h (r+m+1)) (h (r+m)) (h r)
    linarith

/-- The oscillation along a line is at most the sum of the slopes on it. -/
theorem oscillation (hx : x ∈ cube a n) {s : ℤ} (hs : s ∈ Finset.Ico (a i) (a i + n)) (u : Site → ℝ) :
    |u x - u (Function.update x i s)| ≤ row a n (slope u) i x := by
  let h (t : ℤ) : ℝ := u (Function.update x i t)
  have hx' : u x = h (x i) := by simp [h]
  have hr := coord_mem hx i
  have key {r s : ℤ} (hr : r ∈ Finset.Ico (a i) (a i + n)) (hs : s ∈ Finset.Ico (a i) (a i + n))
      (hrs : r ≤ s) : |h s - h r| ≤ row a n (slope u) i x := by
    refine (telescope h hrs).trans ?_
    have hsub : Finset.Ico r s ⊆ Finset.Ico (a i) (a i + n) := by
      intro t ht
      rw [Finset.mem_Ico] at *
      omega
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => ?_)
    · refine Finset.sum_congr rfl fun t ht => ?_
      have he : target (Function.update x i t, i) = Function.update x i (t+1) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [target]
        · simp [target, hj]
      have ht' : t + 1 ∈ Finset.Ico (a i) (a i + n) := by
        rw [Finset.mem_Ico] at *
        omega
      rw [ite_eq_left (he ▸ update_mem hx ht'), slope, he]
    · split
      · exact slope_nonneg _ _
      · exact le_rfl
  rw [hx']
  rcases le_total (x i) s with h' | h'
  · rw [abs_sub_comm]
    exact key hr hs h'
  · exact key hs hr h'

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
