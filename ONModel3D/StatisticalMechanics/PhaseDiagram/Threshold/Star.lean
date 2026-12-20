module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Side

/-! Separate the six bonds at the origin for one-site integration,
continuity/star.md, lines 15–24. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open scoped InnerProductSpace

abbrev Ray := Fin 3 × Bool

def endpoint (L : Side) (a : Ray) : Cube L :=
  if a.2 then project L (Pi.single a.1 1) else -project L (Pi.single a.1 1)

theorem endpoint_ne_zero (L : Side) (a : Ray) : endpoint L a ≠ 0 := by
  unfold endpoint
  split
  · exact step_ne_zero _ _
  · exact neg_ne_zero.mpr (step_ne_zero _ _)

variable {N : ℕ+}

def field (L : Side) (β : ℝ) (η : PeriodicConfig N (Cube L)) : SpinSpace N :=
  ∑ a : Ray, β • (η (endpoint L a)).val

theorem field_continuous (N : ℕ+) (L : Side) (β : ℝ) :
    Continuous (field (N := N) L β) := by
  unfold field
  fun_prop

theorem field_update (L : Side) (β : ℝ) (η : PeriodicConfig N (Cube L)) (s : Spin N) :
    field L β (Function.update η 0 s) = field L β η := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.update_of_ne (endpoint_ne_zero L a)]

def rest (L : Side) (β : ℝ) (η : PeriodicConfig N (Cube L)) : ℝ :=
  ∑ e : Cube L × Fin 3,
    (if e.1 = 0 ∨ e.1 + project L (Pi.single e.2 1) = 0 then 0 else β) *
      ⟪(η e.1).val, (η (e.1 + project L (Pi.single e.2 1))).val⟫_ℝ

theorem rest_continuous (N : ℕ+) (L : Side) (β : ℝ) :
    Continuous (rest (N := N) L β) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_subtypeVal.comp (continuous_apply e.1)).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply (e.1 + project L (Pi.single e.2 1)))))

theorem rest_update (L : Side) (β : ℝ) (η : PeriodicConfig N (Cube L)) (s : Spin N) :
    rest L β (Function.update η 0 s) = rest L β η := by
  refine Finset.sum_congr rfl fun e _ => ?_
  split
  · simp only [zero_mul]
  · rename_i h
    rw [Function.update_of_ne (not_or.mp h).1, Function.update_of_ne (not_or.mp h).2]

private theorem remove_origin {L : Side} {u : Cube L} (hu : u ≠ 0)
    (β : ℝ) (f : Cube L → ℝ) :
    β * ∑ x, f x = (∑ x, (if x = 0 ∨ x + u = 0 then 0 else β) * f x) +
      (β * f 0 + β * f (-u)) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ x, ((if x = 0 ∨ x + u = 0 then 0 else β) * f x +
        ((if x = 0 then β * f x else 0) + (if x = -u then β * f x else 0))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0
      · subst x
        simp [hu]
      · by_cases hy : x = -u
        · simp [hy, hu]
        · simp [hx, hy, add_eq_zero_iff_eq_neg]
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem energy_eq (L : Side) (β : ℝ) (η : PeriodicConfig N (Cube L)) :
    β * torusEnergy (project L) η = rest L β η + ⟪(η 0).val, field L β η⟫_ℝ := by
  simp only [torusEnergy, rest, field, inner_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => lhs; rw [Finset.sum_comm]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [remove_origin (step_ne_zero L i), Fintype.sum_bool]
  simp only [endpoint, Bool.false_eq_true, ↓reduceIte, zero_add, neg_add_cancel,
    real_inner_smul_right]
  rw [real_inner_comm (η 0).val (η (-project L (Pi.single i 1))).val]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
end
