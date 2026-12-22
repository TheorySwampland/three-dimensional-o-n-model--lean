module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Comparison
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Partition

/-! Cost of ending an ordinary XY chain immediately on arrival. In a
three-dimensional free volume at most six bonds change. This is the
zero-step contribution in `non-gaussianity/passage/peak.md`, (3), used
at a first crossing in `non-gaussianity/height/record.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY Sector

section Graph

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

theorem Graph.sum_jump (a : I) :
    (∑ j, g.jump a j) = ∑ e,
      ((if g.right e = a then g.coupling e / 2 else 0) +
        if g.left e = a then g.coupling e / 2 else 0) := by
  have h := jump_sum g a (fun _ => 1)
  rw [Finset.sum_filter,Fintype.sum_prod_type] at h
  simpa [Fintype.sum_bool,Graph.tail,Current.rate] using h

/-- One stay changes the sum of all bond strengths by at most twice
the total outgoing jump rate at the active vertex. -/
theorem Graph.weaken_drop {q : I → ℝ} (h1 : q ≤ 1) (a : I) (t : ℝ) :
    (∑ e, (g.weaken q e - g.weaken (Function.update q a t) e)) ≤
      2 * ∑ j, g.jump a j := by
  rw [g.sum_jump,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have h := g.weaken_mono h1 e
  rw [g.weaken_one] at h
  have hd := (sub_le_self _ (g.weaken_nonneg (Function.update q a t) e)).trans h
  by_cases hr : g.right e = a
  · rw [ite_eq_left hr]
    split <;> linarith only [hd,g.nonneg e]
  rw [ite_eq_right hr,zero_add]
  by_cases hl : g.left e = a
  · rw [ite_eq_left hl]
    linarith only [hd]
  · rw [ite_eq_right hl,mul_zero,Graph.weaken,Graph.weaken,Function.update_of_ne hl,
      Function.update_of_ne hr,sub_self]

theorem vacuum_update_lower {q : I → ℝ} (h1 : q ≤ 1) (a : I) {t : ℝ} (ht : t ≤ q a) :
    Real.exp (-(2 * ∑ j, g.jump a j)) * vacuum g q ≤
      vacuum g (Function.update q a t) := by
  let A := g.weaken q
  let B := g.weaken (Function.update q a t)
  have hd (e) : 0 ≤ (A - B) e := sub_nonneg.mpr (g.weaken_mono (update_le q a ht) e)
  have he : decrease A (A - B) 1 = B := by
    funext e
    rw [decrease,one_mul,Pi.sub_apply,sub_sub_cancel]
  have hb := (partition_bounds g.charge A hd 1
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).1
  rw [he] at hb
  exact le_trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (g.weaken_drop h1 a t))) (vacuum_pos g q).le) hb

end Graph

variable {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site)

/-- The outgoing rate in a free cube is at most `3β`, including its boundary. -/
theorem freeGraph_sum_jump_le (a : ↥Λ) :
    (∑ j, (freeGraph hβ Λ).jump a j) ≤ 3 * β := by
  let g := freeGraph hβ Λ
  let S := Finset.univ.filter fun e : ↥(Current.internalBonds Λ) =>
    g.left e = a ∨ g.right e = a
  have hc : S.card ≤ 6 := by
    refine (Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
      (incident_singleton_card a.val)
    intro e he
    apply mem_incident.mpr
    rcases (Finset.mem_filter.mp he).2 with hl | hr
    · exact .inl (Finset.mem_singleton.mpr (congrArg Subtype.val hl))
    · exact .inr (Finset.mem_singleton.mpr (congrArg Subtype.val hr))
  have hn (e : ↥(Current.internalBonds Λ)) : g.left e ≠ g.right e := by
    intro h
    have he : e.val.1 = target e.val := congrArg Subtype.val h
    have hh := congrFun he e.val.2
    simp [target] at hh
  have he (e : ↥(Current.internalBonds Λ)) :
      (if g.right e = a then g.coupling e / 2 else 0) +
      (if g.left e = a then g.coupling e / 2 else 0) =
        if g.left e = a ∨ g.right e = a then β / 2 else 0 := by
    have hj : g.coupling e = β := rfl
    by_cases h : g.left e = a
    · have hr : g.right e ≠ a := fun hr => hn e (h.trans hr.symm)
      simp [h,hr,hj]
    · simp [h,hj]
  change (∑ j, g.jump a j) ≤ 3 * β
  rw [Graph.sum_jump]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ 6 by exact_mod_cast hc)
    (div_nonneg hβ zero_le_two)).trans_eq (by ring)

theorem freeGraph_maxRate_le : (freeGraph hβ Λ).maxRate ≤ 3 * β :=
  Graph.maxRate_le _ (by positivity) (freeGraph_sum_jump_le hβ Λ)

/-- The terminal holding interval is integrated, even when no jump is made. -/
theorem free_zero_step_lower {q : ↥Λ → ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : ↥Λ) :
    q j * (Real.exp (-(6 * β)) * vacuum (freeGraph hβ Λ) q) ≤
      ∫ t in (0 : ℝ)..q j, vacuum (freeGraph hβ Λ) (Function.update q j t) := by
  have he := freeGraph_sum_jump_le hβ Λ j
  have hb (t : ℝ) (ht : t ∈ Set.Icc 0 (q j)) :
      Real.exp (-(6 * β)) * vacuum (freeGraph hβ Λ) q ≤
        vacuum (freeGraph hβ Λ) (Function.update q j t) :=
    le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [he]))
      (vacuum_pos _ _).le) (vacuum_update_lower _ h1 j ht.2)
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show 0 ≤ q j from h0 j)
    (continuous_const.intervalIntegrable _ _)
    (((continuous_vacuum (freeGraph hβ Λ)).comp (continuous_section q j)).intervalIntegrable _ _) hb
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,Function.comp_apply] using hi

/-- At a previously untouched arrival this cost is uniform in the volume. -/
theorem free_zero_step {q : ↥Λ → ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : ↥Λ) (hj : q j = 1) :
    Real.exp (-(6 * β)) * vacuum (freeGraph hβ Λ) q ≤
      ∫ t in (0 : ℝ)..q j, vacuum (freeGraph hβ Λ) (Function.update q j t) := by
  simpa only [hj,one_mul] using free_zero_step_lower hβ Λ h0 h1 j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
