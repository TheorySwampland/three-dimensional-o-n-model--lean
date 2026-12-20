module

public import ONModel3D.StatisticalMechanics.Directional.Path

/-! A self-avoiding path needs at least the lattice distance in steps
and one more vertex than steps, ising-ii/random.md, lines 58 and 110. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

def steps (x y : Site) : ℕ := ∑ i : Fin 3, Int.natAbs (x i - y i)

theorem steps_self (x : Site) : steps x x = 0 := by simp [steps]

theorem steps_symm (x y : Site) : steps x y = steps y x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg (x i - y i), neg_sub]

theorem steps_triangle (x y z : Site) : steps x z ≤ steps x y + steps y z := by
  rw [steps, steps, steps, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [sub_add_sub_cancel] using Int.natAbs_add_le (x i - y i) (y i - z i)

theorem steps_adjacent {x y : Site} (h : y ∈ adjacent x) : steps x y = 1 := by
  obtain ⟨i, rfl | rfl⟩ := mem_adjacent.mp h <;>
    rw [steps, Fintype.sum_eq_single i] <;> simp [Pi.single_apply]

variable {x y : Site} {n : ℕ} {U : Finset Site}

theorem path_support {K : Site → Site → ℝ} (h : path K y n U x ≠ 0) :
    steps x y ≤ n ∧ n < U.card := by
  induction n generalizing U x with
  | zero =>
    rw [path] at h
    obtain ⟨rfl, hx⟩ := of_not_not fun hn => h (ite_eq_right hn)
    exact ⟨(steps_self _).le, Finset.card_pos.mpr ⟨_, hx⟩⟩
  | succ n ih =>
    have hx : x ∈ U := by_contra fun hn => h (by rw [path, ite_eq_right hn])
    rw [path_step hx] at h
    obtain ⟨z, hz, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hd, hc⟩ := ih (U := U.erase x) (x := z) (right_ne_zero_of_mul hn)
    have he := steps_adjacent (mem_around.mp hz).2
    rw [Finset.card_erase_of_mem hx] at hc
    exact ⟨(steps_triangle x z y).trans (by omega), by omega⟩

theorem path_eq_zero (h : n < steps x y) (K : Site → Site → ℝ) (U : Finset Site) :
    path K y n U x = 0 :=
  by_contra fun hn => h.not_ge (path_support hn).1

theorem path_eq_zero_of_card (h : U.card ≤ n) (K : Site → Site → ℝ) :
    path K y n U x = 0 :=
  by_contra fun hn => h.not_gt (path_support hn).2

end QFTModel.ONModel3D.StatisticalMechanics.Directional
