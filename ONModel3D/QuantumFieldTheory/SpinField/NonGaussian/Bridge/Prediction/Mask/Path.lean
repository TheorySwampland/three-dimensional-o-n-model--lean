module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path.Result

/-! Paths of the masked graph never spend time on the fixed spins. Multiplying by the internal partition factor restores exactly the terminal weight of the restricted bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
variable (g : Bridge.Graph I E) (S : Finset I) (ξ : I → Spin 2)

def normal (q : I → ℝ) := fixedVacuum g S ξ (freeze S q) / fixedFactor g S ξ

theorem normal_cont : Continuous (normal g S ξ) := by
  have hf : Continuous (freeze S) := by
    refine continuous_pi fun i => ?_
    by_cases h : i ∈ S
    · simp only [freeze,ite_eq_left h]
      exact continuous_const
    simp only [freeze,ite_eq_right h]
    exact continuous_apply _
  exact ((fixed_cont g S).comp (continuous_const.prodMk hf)).div_const _

theorem normal_pos (q : I → ℝ) : 0 < normal g S ξ q :=
  div_pos (fixed_pos g S ξ _) (factor_pos g S ξ)

theorem normal_eq (q : I → ℝ) :
    fixedFactor g S ξ * normal g S ξ q = fixedVacuum g S ξ (freeze S q) :=
  mul_div_cancel₀ _ (factor_pos g S ξ).ne'

theorem represents :
    Path.Represents (mask g S) (field g S (fixed S ξ)) (normal g S ξ) := by
  intro q hq _
  apply mul_left_cancel₀ (factor_pos g S ξ).ne'
  exact (zero_eq g S ξ hq).trans (normal_eq g S ξ q).symm

theorem mask_run {a : I} (ha : a ∉ S) (w : List I) (f : History I → ℝ≥0∞) (h : History I) :
    run (mask g S) a w f h =
      if ∀ i ∈ a :: w, i ∉ S then run g a w f h else 0 := by
  induction w generalizing a h with
  | nil => simp [ha]
  | cons j w ih =>
    by_cases hj : j ∈ S
    · simp [run_cons,mask_jump,hj]
    rw [run_cons,mask_jump,ite_eq_right (not_or.mpr ⟨ha,hj⟩),funext (ih hj),run_cons]
    have hi : (∀ i ∈ a :: j :: w, i ∉ S) ↔ ∀ i ∈ j :: w, i ∉ S :=
      List.forall_mem_cons.trans (and_iff_right ha)
    simp only [hi]
    split <;> simp_all only [hold_zero,mul_zero]

theorem path {a b : I} (ha : a ∉ S) (hb : b ∉ S) :
    ENNReal.ofReal (fixedFactor g S ξ) *
      Walk.integral (mask g S) (Walk.stop b (normal g S ξ)) a (initial 1) ≤
        restrictedMass g S (fixedVacuum g S ξ) a b := by
  have hm : Measurable (fun h : History I => ENNReal.ofReal (normal g S ξ (h 0))) :=
    ((normal_cont g S ξ).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal
  rw [Walk.integral,Walk.series,← ENNReal.tsum_mul_left,restrictedMass]
  refine tsum_le_tsum fun w => ?_
  rw [Walk.run_stop]
  by_cases he : finish a w = b
  · rw [ite_eq_left he,mask_run g S ha]
    by_cases hw : ∀ i ∈ a :: w, i ∉ S
    · rw [ite_eq_left hw,ite_eq_left ⟨he,hw⟩,← run_const_mul _ _ _ _ (measurable_hold _ hm)]
      refine run_mono g a w (h := initial 1) zero_le_one ?_
      intro u _ _ _ hu
      rw [← hold_const_mul _ _ hm]
      refine (hold_congr _ _ ?_).le
      intro t _
      rw [← ENNReal.ofReal_mul (factor_pos g S ξ).le,normal_eq]
      have ht : freeze S (record b u t 0) = record b u t 0 := by
        funext i
        by_cases hi : i ∈ S
        · have hn : i ∉ (a :: w).dropLast := fun h => hw i (List.mem_of_mem_dropLast h) hi
          rw [freeze,ite_eq_left hi,record_zero,Function.update_of_ne (show i ≠ b by
            rintro rfl; exact hb hi),hu i hn]
          rfl
        exact ite_eq_right hi
      rw [ht]
    rw [ite_eq_right hw,mul_zero]
    exact zero_le
  rw [ite_eq_right he,mul_zero]
  exact zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
