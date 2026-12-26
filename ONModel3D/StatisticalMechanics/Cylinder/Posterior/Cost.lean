module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mirror

/-! Changing a finite list of spins changes at most six directed bonds per site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {I T : Type} [Fintype I] [AddCommGroup T] [Fintype T]
  {β h : ℝ} {p : Site →+ T}

variable {σ τ : T → Spin N}

omit [AddCommGroup T] in
theorem distance (j : I ↪ T) (he : ∀ x, x ∉ Set.range j → σ x = τ x) :
    (∑ i, ‖(σ i).val - (τ i).val‖) ≤ 2 * Fintype.card I := by
  have hh : (∑ i, ‖(σ i).val - (τ i).val‖) =
      ∑ i ∈ Finset.univ.map j, ‖(σ i).val - (τ i).val‖ := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hi
    rw [he i hi, sub_self, norm_zero]
  rw [hh, Finset.sum_map]
  refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => (norm_sub_le _ _).trans ?_).trans_eq ?_
  · rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_add_one_eq_two]
  rw [Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem bond_distance (s t u v : Spin N) :
    |⟪s.val,u.val⟫_ℝ - ⟪t.val,v.val⟫_ℝ| ≤ ‖s.val - t.val‖ + ‖u.val - v.val‖ := by
  rw [← sub_add_sub_cancel ⟪s.val,u.val⟫_ℝ ⟪t.val,u.val⟫_ℝ ⟪t.val,v.val⟫_ℝ,
    ← inner_sub_left, ← inner_sub_right]
  refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans_eq ?_)
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, one_mul]

theorem energy_distance (j : I ↪ T) (he : ∀ x, x ∉ Set.range j → σ x = τ x)
    (p : Site →+ T) :
    |torusEnergy p σ - torusEnergy p τ| ≤ 12 * Fintype.card I := by
  let d (x : T) := ‖(σ x).val - (τ x).val‖
  have hd : ∑ x, d x ≤ 2 * Fintype.card I := distance j he
  simp only [torusEnergy, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (4 * (Fintype.card I : ℝ)) fun a _ => ?_).trans_eq ?_)
  · let u := p (Pi.single a 1)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => bond_distance _ _ _ _).trans ?_)
    change ∑ x, (d x + d (x + u)) ≤ _
    rw [Finset.sum_add_distrib, show ∑ x, d (x + u) = ∑ x, d x from
      Equiv.sum_comp (Equiv.addRight u) d]
    linarith only [hd]
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  norm_num
  ring

def expense (β h : ℝ) := Real.exp (12 * |β| + 2 * |h|)

theorem expense_pos (β h : ℝ) : 0 < expense β h := Real.exp_pos _

theorem action_le (β h : ℝ) (p : Site →+ T) (j : I ↪ T)
    (he : ∀ x, x ∉ Set.range j → σ x = τ x) :
    Real.exp (Sign.action β p h σ) ≤
      expense β h ^ Fintype.card I * Real.exp (Sign.action β p h τ) := by
  have hs : |(∑ i, (σ i).val 0) - ∑ i, (τ i).val 0| ≤ 2 * Fintype.card I := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ =>
      PiLp.norm_apply_le ((σ x).val - (τ x).val) 0).trans (distance j he))
  rw [expense, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add]
  have hu := (abs_le.mp (abs_mul β (torusEnergy p σ - torusEnergy p τ) ▸
    mul_le_mul_of_nonneg_left (energy_distance j he p) (abs_nonneg β) :
      |β * (torusEnergy p σ - torusEnergy p τ)| ≤ _)).2
  have hv := (abs_le.mp (le_trans (abs_mul h _).le
    (mul_le_mul_of_nonneg_left hs (abs_nonneg h)))).2
  unfold Sign.action
  linarith only [hu,hv]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
