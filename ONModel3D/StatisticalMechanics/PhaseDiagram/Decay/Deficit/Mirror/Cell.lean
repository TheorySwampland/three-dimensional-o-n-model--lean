module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Fine

/-! The parity cells used for the row kernels in slow/fine.md and deficit-mirror.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

variable {o x y z : Site} {d : ℕ}

/-- A coordinate belongs to the interval of grid index `i` iff its quotient is `i`. -/
theorem grid_interval {u a i : ℤ} (hd : 1 ≤ d) :
    (a + d * i ≤ u ∧ u ≤ a + d * i + (d - 1)) ↔ (u - a) / d = i := by
  have h : (0:ℤ) < d := by omega
  rw [show (u - a) / (d:ℤ) = i ↔ i ≤ (u - a) / d ∧ (u - a) / d < i + 1 by omega,
    Int.le_ediv_iff_mul_le h, Int.ediv_lt_iff_lt_mul h, add_mul, one_mul, mul_comm i]
  omega

theorem mem_cell : y ∈ cell o d x ↔ 1 ≤ d ∧
    (∀ c, (y c - o c) / d = (x c - o c) / d) ∧ (∀ c, y c % 2 = x c % 2) := by
  rw [cell, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    have hd : 1 ≤ d := by
      have h₁ := hl 0
      have h₂ := hu 0
      dsimp only at h₁ h₂
      omega
    exact ⟨hd, fun c => (grid_interval hd).1 ⟨hl c, hu c⟩, hp⟩
  · rintro ⟨hd, h, hp⟩
    exact ⟨⟨fun c => ((grid_interval hd).2 (h c)).1, fun c => ((grid_interval hd).2 (h c)).2⟩, hp⟩

theorem mem_cell_self (o : Site) (hd : 1 ≤ d) (x : Site) : x ∈ cell o d x :=
  mem_cell.2 ⟨hd, fun _ => rfl, fun _ => rfl⟩

theorem mem_cell_symm (h : y ∈ cell o d x) : x ∈ cell o d y := by
  obtain ⟨hd, hq, hp⟩ := mem_cell.1 h
  exact mem_cell.2 ⟨hd, fun c => (hq c).symm, fun c => (hp c).symm⟩

theorem mem_cell_trans (h : y ∈ cell o d x) (h' : z ∈ cell o d y) : z ∈ cell o d x := by
  obtain ⟨hd, hq, hp⟩ := mem_cell.1 h
  obtain ⟨_, hq', hp'⟩ := mem_cell.1 h'
  exact mem_cell.2 ⟨hd, fun c => (hq' c).trans (hq c), fun c => (hp' c).trans (hp c)⟩

theorem cell_eq_of_mem (h : y ∈ cell o d x) : cell o d y = cell o d x := by
  ext z
  exact ⟨mem_cell_trans h, mem_cell_trans (mem_cell_symm h)⟩

theorem cell_parity (h : y ∈ cell o d x) (c : Fin 3) : y c % 2 = x c % 2 :=
  (mem_cell.1 h).2.2 c

theorem cell_dist (h : y ∈ cell o d x) (c : Fin 3) : |y c - x c| < (d:ℤ) := by
  obtain ⟨hd, hq, _⟩ := mem_cell.1 h
  have h₁ := (grid_interval hd).2 (hq c)
  have h₂ := (grid_interval (a := o c) (u := x c) hd).2 rfl
  rw [abs_lt]
  omega

theorem cell_dist_real (h : y ∈ cell o d x) (c : Fin 3) : |(y c : ℝ) - x c| < d := by
  exact_mod_cast cell_dist h c

theorem cell_one (o x : Site) : cell o 1 x = {x} := by
  ext y
  rw [mem_singleton]
  refine ⟨fun h => funext fun c => ?_, by rintro rfl; exact mem_cell_self o le_rfl _⟩
  have := abs_lt.1 (cell_dist h c)
  omega

theorem card_cell_le (o : Site) (d : ℕ) (x : Site) : #(cell o d x) ≤ d ^ 3 := by
  refine (card_filter_le _ _).trans ?_
  rw [Pi.card_Icc]
  have e (u : ℤ) : #(Icc u (u + (d - 1))) = d := by rw [Int.card_Icc]; omega
  simp only [e, prod_const, card_univ, Fintype.card_fin, le_refl]

theorem mem_front₀ {p : ℤ} {g h R : ℕ} :
    x ∈ front₀ p g h R ↔ p + g ≤ x 0 ∧ x 0 ≤ p + h ∧
      |x 1| ≤ (2*R:ℤ) ∧ |x 2| ≤ (2*R:ℤ) := by
  rw [front₀, mem_Icc, abs_le, abs_le]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨hl 0, hu 0, ⟨hl 1, hu 1⟩, hl 2, hu 2⟩
  · rintro ⟨h₀, h₀', ⟨h₁, h₁'⟩, h₂, h₂'⟩
    exact ⟨fun c => by fin_cases c; exact h₀; exact h₁; exact h₂,
      fun c => by fin_cases c; exact h₀'; exact h₁'; exact h₂'⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
