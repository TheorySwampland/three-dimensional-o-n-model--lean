module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Stationary

/-! The frozen signs in two matching environments differ only on the
exterior of the update. The uniform comparison on a cube costs twice
the shell energy bound, once for the weight and once for its mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

open Pressure

theorem assign_eq_on (he : projection u σ = projection u τ) (b : Assignment Λ)
    {x : Site} (hx : x ∈ Λ) : assign u σ b x = assign u τ b x := by
  rw [assign_in _ _ _ hx,assign_in _ τ _ hx]
  exact congrArg _ (congrFun (positive_of_projection he) x)

theorem factor_le (he : projection u σ = projection u τ) (β : ℝ) (r : ℕ)
    (b : Assignment (box (r+1))) :
    factor u β σ b ≤ Real.exp (124 * |β| * ((box (r+1) \ box r).card:ℝ)) * factor u β τ b := by
  have hi : energy N (core r) (assign u σ b) = energy N (core r) (assign u τ b) := by
    rw [energy_apply,energy_apply]
    apply Finset.sum_congr rfl
    intro e he'
    have hx := (Finset.mem_product.mp he').1
    have hy : target e ∈ box (r+1) := (step_mem_box_succ hx e.2).1
    rw [bondValue_apply,bondValue_apply,assign_eq_on he b (box_succ r hx),assign_eq_on he b hy]
  rw [factor_energy,factor_energy,← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add,
    ← mul_sub,energy_split,energy_split,hi,add_sub_add_right_eq_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have hh := Infrared.shell_card_le_boundary r
  rw [show (124:ℝ) * |β| * ((box (r+1) \ box r).card:ℝ) =
    |β| * (124 * ((box (r+1) \ box r).card:ℝ)) by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub _ _).trans ((add_le_add (abs_energy_le _ _) (abs_energy_le _ _)).trans
    (by linarith only [hh]))

theorem chance_le (he : projection u σ = projection u τ) (β : ℝ) (r : ℕ)
    (b : Assignment (box (r+1))) :
    chance u β σ b ≤ Real.exp (248 * |β| * ((box (r+1) \ box r).card:ℝ)) * chance u β τ b := by
  let a := 124 * |β| * ((box (r+1) \ box r).card:ℝ)
  have hm : mass u β (box (r+1)) τ ≤ Real.exp a * mass u β (box (r+1)) σ := by
    rw [mass,mass,Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => factor_le he.symm β r c
  rw [chance,chance,← mul_div_assoc,div_le_div_iff₀ (mass_pos _ _ _ _) (mass_pos _ _ _ _)]
  refine (mul_le_mul (factor_le he β r b) hm (mass_pos _ _ _ _).le
    (mul_pos (Real.exp_pos _) (factor_pos _ _ _ _)).le).trans_eq ?_
  rw [show (248:ℝ) * |β| * ((box (r+1) \ box r).card:ℝ) = a+a by unfold a; ring,Real.exp_add]
  change Real.exp a * _ * (Real.exp a * _) = _
  ring

theorem update_le_surface (he : projection u σ = projection u τ) (β : ℝ) (r : ℕ)
    {F : SpinConfiguration N → ℝ} (hp : ∀ σ, 0 ≤ F σ) (hd : DependsOn F (box (r+1) : Set Site)) :
    update u β (box (r+1)) F σ ≤ Real.exp (248 * |β| * ((box (r+1) \ box r).card:ℝ)) *
      update u β (box (r+1)) F τ := by
  rw [update,update,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [hd (show ∀ x ∈ (box (r+1) : Set Site), assign u σ b x = assign u τ b x
    from fun _ hx => assign_eq_on he b hx),mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (chance_le he β r b) (hp _)

theorem limit_le_surface (u : Spin N) (hβ : 0 ≤ β) (σ : SpinConfiguration N) (r : ℕ)
    {F : SpinConfiguration N → ℝ} (hc : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hd : DependsOn F (box (r+1) : Set Site)) :
    (∫ τ, F τ ∂(limitLaw u β σ).toMeasure) ≤
      Real.exp (248 * |β| * ((box (r+1) \ box r).card:ℝ)) * update u β (box (r+1)) F σ := by
  apply le_of_tendsto (tendsto_plus u hβ σ hc)
  filter_upwards [eventually_ge_atTop (box (r+1))] with Ω hΩ
  rw [← plus_consistent hΩ]
  apply update_le
  intro b
  exact update_le_surface ((projection_assign _ _ b).trans (projection_positive u σ)) β r hp hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
