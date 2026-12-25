module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Local

/-! A local kernel contracted with itself, deficit-mirror.md, L1.3 and L2.1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

variable {o x y : Site} {d k : ℕ} {b : ℝ} {H : Site → Site → ℝ}

/-- The two ends of one slot, after summing out the row. -/
def rowGram (o : Site) (d : ℕ) (H : Site → Site → ℝ) (x y : Site) : ℝ :=
  ∑ z ∈ cell o d x, H z x * H z y

theorem Local.rowGram_eq (h : Local o d b H) {S : Finset Site} (hs : cell o d x ⊆ S) (y : Site) :
    rowGram o d H x y = ∑ z ∈ S, H z x * H z y :=
  h.transpose.sum_cell hs (fun z => H z y)

theorem Local.rowGram_zero (h : Local o d b H) (hy : y ∉ cell o d x) : rowGram o d H x y = 0 :=
  sum_eq_zero fun z hz => by rw [h.zero (fun he => hy (mem_cell_trans hz he)), mul_zero]

theorem Local.gram (h : Local o d b H) :
    Local o d ((2 + b) * b) (rowGram o d H) := by
  have hb := h.nonneg
  obtain ⟨a, ha, hK⟩ := h.bound
  refine ⟨h.side, fun x y hxy => by_contra fun hy => hxy (h.rowGram_zero hy),
    a, ha, fun x y => ?_⟩
  by_cases hy : y ∈ cell o d x
  · let U := cell o d x
    let K : Site → Site → ℝ := fun z v => H z v - if z = v then a else 0
    have he : rowGram o d H x y - (if x = y then a else 0) =
        (∑ z ∈ U, H z x * K z y) + K y x * a := by
      simp only [rowGram, U, K, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq',
        ite_eq_left hy]
      rcases ha with rfl | rfl
      · simp
      · by_cases hxy : x = y
        · subst y
          simp
        · simp [hxy, Ne.symm hxy]
    have h₁ : |∑ z ∈ U, H z x * K z y| ≤ (1 + b) * (b / (d:ℝ)^3) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun z _ => ?_).trans ((sum_mul _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (h.col_le x U) (by positivity)))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hK z y) (abs_nonneg _)
    have h₂ : |K y x * a| ≤ b / (d:ℝ)^3 := by
      rcases ha with rfl | rfl
      · rw [mul_zero, abs_zero]
        positivity
      · rw [mul_one]
        exact hK y x
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  · have hxy : x ≠ y := by rintro rfl; exact hy (mem_cell_self _ h.side _)
    rw [h.rowGram_zero hy, ite_eq_right hxy, sub_zero, abs_zero]
    positivity

theorem High.gram (h : High o d k b H) :
    High o d k ((2 + b) * b) (rowGram o d H) := by
  refine ⟨h.toLocal.gram, fun x e he => ?_⟩
  simp only [rowGram, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun z hz => ?_
  rw [← mul_sum]
  have h₁ := h.kill z e he
  rw [cell_eq_of_mem hz] at h₁
  rw [h₁, mul_zero]

theorem Low.gram (h : Low o d k b H) : rowGram o d H = H := by
  funext x y
  exact (sum_congr rfl fun z _ => congrArg (· * H z y) (h.symmetric z x)).trans (h.square x y)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
