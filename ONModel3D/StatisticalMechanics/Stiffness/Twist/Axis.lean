module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Kernel

/-! Values on a normal axis are nonnegative and decrease. They control the
kernel at every site beyond the corresponding plane, and the late steps along
the normal gain the number of steps in the denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

namespace IsPositive

variable {L : Type} {G : L → L → Site → ℝ} {R : Dir → L → L} {A : ℝ}

theorem axial_abs_le (h : IsPositive G R A) (v : Dir) (l : L) (n : ℕ) : axial G R v l n ≤ A :=
  (le_abs_self _).trans (h.abs_le _ _ _)

private theorem axis_level (v : Dir) : ∀ i, 4 ≤ level v ((![(2:ℤ) • vec v,(2:ℤ) • vec v] : Fin 2 → Site) i) := by
  have h : 4 ≤ level v ((2:ℤ) • vec v) := by rw [level_smul, level_vec]; norm_num
  intro i
  fin_cases i <;> exact h

private theorem axis_eq (h : IsPositive G R A) (v : Dir) (l : L) (n : ℕ) :
    moved G R v ![1,0] ![R v l,l] ![(2:ℤ) • vec v,(2:ℤ) • vec v] n = axial G R v l (n+2) := by
  rw [h.mixed_eq]
  ring

theorem axial_nonneg (h : IsPositive G R A) (v : Dir) (l : L) (n : ℕ) :
    0 ≤ axial G R v l (n+2) := by
  rw [← axis_eq h]
  exact h.moved_nonneg (axis_level v) n

theorem axial_convex (h : IsPositive G R A) (v : Dir) (l : L) (n : ℕ) :
    0 ≤ axial G R v l (n+2) - 2 * axial G R v l (n+1+2) + axial G R v l (n+2+2) := by
  rw [← axis_eq h, ← axis_eq h, ← axis_eq h]
  exact h.moved_convex (axis_level v) n

theorem axial_antitone (h : IsPositive G R A) (v : Dir) (l : L) {i j : ℕ} (hi : 2 ≤ i)
    (hij : i ≤ j) : axial G R v l j ≤ axial G R v l i := by
  have ha := antitone_of_convex (a := fun n => axial G R v l (n+2)) (fun n => h.abs_le _ _ _)
    (h.axial_convex v l)
  have := ha (show i-2 ≤ j-2 by omega)
  simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel (hi.trans hij)] using this

theorem axial_increment (h : IsPositive G R A) (v : Dir) (l : L) {i j : ℕ} (hi : 2 ≤ i)
    (hij : i ≤ j) : axial G R v l j - axial G R v l (j+1) ≤ axial G R v l i - axial G R v l (i+1) := by
  have := increment_le (a := fun n => axial G R v l (n+2)) (h.axial_convex v l)
    (show i-2 ≤ j-2 by omega)
  rwa [show i-2+2 = i by omega, show j-2+2 = j by omega, show i-2+1+2 = i+1 by omega,
    show j-2+1+2 = j+1 by omega] at this

theorem mul_axial_increment (h : IsPositive G R A) (v : Dir) (l : L) {i : ℕ} (hi : 2 ≤ i) (k : ℕ) :
    (k+1) * (axial G R v l (i+k) - axial G R v l (i+k+1)) ≤ axial G R v l i := by
  have := mul_increment_le (a := fun n => axial G R v l (n+2)) (h.axial_nonneg v l)
    (h.axial_convex v l) (i-2) k
  rwa [show i-2+2 = i by omega, show i-2+k+2 = i+k by omega,
    show i-2+k+1+2 = i+k+1 by omega] at this

/-- Every site beyond a plane is a multiple of the normal away from a site close to it. -/
theorem exists_base (v : Dir) (z : Site) {p : ℕ} (hp : 2 ≤ p) (hz : 2 * (p:ℤ) ≤ level v z) :
    ∃ (x : Site) (q n : ℕ), level v x = q + 2 ∧ 2 ≤ q ∧ p ≤ n + 2 ∧ z = x + (n:ℤ) • vec v := by
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ level v z / 2 - 2 by omega)
  have hl : level v (z - (n:ℤ) • vec v) = level v z - n * 2 := by
    rw [level_sub, level_smul, level_vec]
  obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ level v z - n * 2 - 2 by omega)
  exact ⟨z - (n:ℤ) • vec v, q, n, by rw [hl]; omega, by omega, by omega, by abel⟩

theorem value_le (h : IsPositive G R A) {v : Dir} {l m : L} {z : Site} {p : ℕ} {M : ℝ}
    (hp : 2 ≤ p) (hz : 2 * (p:ℤ) ≤ level v z) (hM : ∀ l, axial G R v l p ≤ M) :
    |G l m z| ≤ M := by
  obtain ⟨x,q,n,hx,hq,hn,rfl⟩ := exists_base v z hp hz
  have h1 := (h.mixed_le l m hx hq n).1
  have h2 := (h.axial_antitone v l hp hn).trans (hM l)
  have h3 := (h.axial_antitone v (R v m) hp (show p ≤ q + n by omega)).trans (hM _)
  have h4 := h.axial_nonneg v l n
  have h5 : 0 ≤ axial G R v (R v m) (q+n) := by
    have := h.axial_nonneg v (R v m) (q-2+n)
    rwa [show q-2+n+2 = q+n by omega] at this
  have hM0 := h4.trans h2
  refine abs_le_of_sq_le_sq (h1.trans ?_) hM0
  rw [sq]
  exact mul_le_mul h2 h3 h5 hM0

theorem step_le (h : IsPositive G R A) {v : Dir} {l m : L} {z : Site} {i k : ℕ} {M : ℝ}
    (hi : 2 ≤ i) (hz : 2 * ((i+k : ℕ):ℤ) ≤ level v z) (hM : ∀ l, axial G R v l i ≤ M) :
    (k+1) * |G l m (z + vec v) - G l m z| ≤ M := by
  obtain ⟨x,q,n,hx,hq,hn,rfl⟩ := exists_base v z (show 2 ≤ i+k by omega) hz
  have h1 := (h.mixed_le l m hx hq n).2
  have hk : (0:ℝ) < k+1 := by positivity
  have he (l : L) {j : ℕ} (hj : i + k ≤ j) :
      0 ≤ axial G R v l j - axial G R v l (j+1) ∧
        axial G R v l j - axial G R v l (j+1) ≤ M / (k+1) := by
    refine ⟨sub_nonneg.mpr (h.axial_antitone v l (by omega) (Nat.le_succ j)), ?_⟩
    rw [le_div_iff₀' hk]
    exact (mul_le_mul_of_nonneg_left (h.axial_increment v l (by omega) hj) hk.le).trans
      ((h.mul_axial_increment v l hi k).trans (hM l))
  obtain ⟨a1,a2⟩ := he l hn
  obtain ⟨b1,b2⟩ := he (R v m) (show i+k ≤ q+n by omega)
  have hM0 := a1.trans a2
  rw [show n+1+2 = n+2+1 by ring, show q+(n+1) = q+n+1 by ring] at h1
  have h2 := abs_le_of_sq_le_sq (h1.trans ((mul_le_mul a2 b2 b1 hM0).trans_eq (sq _).symm)) hM0
  have hs : x + (n:ℤ) • vec v + vec v = x + ((n+1 : ℕ):ℤ) • vec v := by
    push_cast
    module
  rw [hs, abs_sub_comm, ← le_div_iff₀' hk]
  exact h2

end IsPositive

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
