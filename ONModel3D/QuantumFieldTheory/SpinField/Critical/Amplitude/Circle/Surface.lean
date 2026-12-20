module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Boundary

/-! Changing the exterior affects only the shell energy. Use its bound
once for the unnormalized integral and once for the circle partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record)

variable {N : ℕ+} {i j : Fin N} {D Λ J : Finset Site} {F : SpinConfiguration N → ℝ}
open Pressure

def halfCost (β : ℝ) (r : ℕ) := 124 * |β| * ((box (r+1) \ box r).card : ℝ)

theorem weight_shell (β : ℝ) (r : ℕ) (τ ξ : SpinConfiguration N)
    (η : Pattern N (box (r+1))) :
    weight β (box (r+1)) (fun x => (τ x).val) η ≤
      Real.exp (halfCost β r) * weight β (box (r+1)) (fun x => (ξ x).val) η := by
  rw [weight_energy,weight_energy,← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,energy_split,energy_split,energy_core_eq r τ ξ η,add_sub_add_right_eq_sub]
  have he := mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (abs_energy_le (shell r) (fillRegion (box (r+1)) τ η))
      (abs_energy_le (shell r) (fillRegion (box (r+1)) ξ η)))) (abs_nonneg β)
  refine he.trans ?_
  unfold halfCost
  linarith only [mul_le_mul_of_nonneg_left (Infrared.shell_card_le_boundary r) (abs_nonneg β)]

theorem circleZ_shell (h : i ≠ j) (β : ℝ) (r : ℕ)
    (U : Record i j) (τ ξ : SpinConfiguration N) :
    circleZ h β τ (inside (box (r+1)) U) ≤
      Real.exp (halfCost β r) * circleZ h β ξ (inside (box (r+1)) U) := by
  let W := inside (box (r+1)) U
  have hi (σ : SpinConfiguration N) := (continuous_circleWeight h β σ W).integrable_of_hasCompactSupport
    (μ := XY.product (↥(box (r+1)))) (.of_compactSpace _)
  rw [circleZ,circleZ,← integral_const_mul]
  exact integral_mono (hi τ) ((hi ξ).const_mul _) (fun z => weight_shell β r τ ξ _)

theorem circleIntegral_shell (h : i ≠ j) (β : ℝ) (r : ℕ)
    (U : Record i j) (τ ξ : SpinConfiguration N) (hf : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hd : DependsOn F (box (r+1) : Set Site)) :
    circleIntegral h β τ (inside (box (r+1)) U) F ≤
      Real.exp (halfCost β r) * circleIntegral h β ξ (inside (box (r+1)) U) F := by
  let W := inside (box (r+1)) U
  have hi (σ : SpinConfiguration N) :=
    ((hf.comp (continuous_updateSample h σ W)).mul
      (continuous_circleWeight h β σ W)).integrable_of_hasCompactSupport
        (μ := XY.product (↥(box (r+1)))) (.of_compactSpace _)
  rw [circleIntegral,circleIntegral,← integral_const_mul]
  refine integral_mono (hi τ) ((hi ξ).const_mul _) ?_
  intro z
  have he : F (updateSample h τ W z) = F (updateSample h ξ W z) := by
    apply hd
    intro x hx
    change x ∈ box (r+1) at hx
    simp [updateSample,fillRegion,hx]
  unfold W at he
  dsimp only
  rw [he,mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (weight_shell β r τ ξ _) (hn _)

theorem regenerate_surface (h : i ≠ j) (β : ℝ) (r : ℕ)
    (U : Record i j) (τ ξ : SpinConfiguration N) (hf : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hd : DependsOn F (box (r+1) : Set Site)) :
    regenerate h β (box (r+1)) U τ F ≤
      Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
        regenerate h β (box (r+1)) U ξ F := by
  let W := inside (box (r+1)) U
  have hp : 0 ≤ circleIntegral h β ξ W F :=
    integral_nonneg fun _ => mul_nonneg (hn _) (Real.exp_pos _).le
  have hτ := circleZ_pos h β τ W
  have hξ := circleZ_pos h β ξ W
  have he : 248 * |β| * ((box (r+1) \ box r).card : ℝ) = halfCost β r + halfCost β r := by
    unfold halfCost
    ring
  rw [regenerate,regenerate,he,Real.exp_add,← mul_div_assoc,div_le_div_iff₀ hτ hξ]
  refine (mul_le_mul (circleIntegral_shell h β r U τ ξ hf hn hd)
    (circleZ_shell h β r U ξ τ) hξ.le (mul_nonneg (Real.exp_pos _).le hp)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
