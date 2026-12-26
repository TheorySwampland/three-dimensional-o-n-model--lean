module

public import ONModel3D.StatisticalMechanics.Susceptibility.Section.Result

/-! Removing an auxiliary field at a cost bounded by its strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle

open Filter
open Stiffness.Slab (Plate fieldPotential)
open FixedCenter.Large.Charge (plane level level_pos level_potential_le)
open Pressure (sectionLog bulk gain)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {M : ℕ} [NeZero M]

theorem projection_bound (i : Fin N) (s : Plate M → Spin N) :
    |∑ x, (s x).val i| ≤ (M : ℝ)^2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ =>
    ExternalField.Decay.abs_coord_le x i s).trans_eq ?_)
  simp [sq]

/-- A uniform field changes the normalized section pressure by at most its
strength, with no restriction on the imaginary tilt. -/
theorem section_field_le (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) (M : ℕ) [NeZero M] :
    sectionLog β hij h t M ≤ sectionLog β hij 0 t M + |h| := by
  let T := fun _ : Plate M => (plane hij).turn
  let u := fun _ : Plate M => t
  have h1 : level β T u (fieldPotential β i h M) ≤
      Real.exp (|h| * (M:ℝ)^2) * level β T u (fieldPotential β i 0 M) := by
    refine level_potential_le T u fun s => ?_
    simp only [fieldPotential, ContinuousMap.add_apply, ContinuousMap.coe_mk, zero_mul, add_zero]
    refine add_le_add le_rfl ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (projection_bound i s) (abs_nonneg _)
  have h2 := Real.log_le_log (level_pos hβ T u _) h1
  rw [Real.log_mul (Real.exp_pos _).ne' (level_pos hβ T u _).ne', Real.log_exp, add_comm] at h2
  refine (div_le_div_of_nonneg_right h2 (sq_nonneg (M : ℝ))).trans_eq ?_
  have hm : 0 < M := NeZero.pos M
  rw [add_div, mul_div_cancel_right₀ _ (by positivity : (M:ℝ)^2 ≠ 0)]
  rfl

theorem bulk_field_le (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) :
    bulk β hij h t ≤ bulk β hij 0 t + |h| :=
  le_of_tendsto_of_tendsto' (Section.tendsto hβ hij h t)
    ((Section.tendsto hβ hij 0 t).add_const |h|)
    fun m => section_field_le hβ hij h t (m+1)

theorem field_le (hβ : 0 ≤ β) (hij : i ≠ j) {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    bulk β hij h t - bulk β hij 0 0 ≤ gain β hij 0 t + h := by
  have h1 := bulk_field_le hβ hij h t
  rw [abs_of_nonneg hh] at h1
  rw [gain]
  linarith only [h1]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle
end
