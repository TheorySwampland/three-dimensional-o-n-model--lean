module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Comparison

/-! For each output value, the spin covariance with its evidence
is controlled by the restricted ordinary walks with the tilted
partition function at their terminals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

namespace Tilt
variable {g : NonGaussian.Bridge.Graph I E} {S : Finset I} (T : Tilt g S)

theorem path_bound {a b : I} (ha : a ∉ S) (hb : b ∉ S) :
    ENNReal.ofReal T.scale *
      Walk.integral (mask g S) (Walk.stop b T.normal) a (initial 1) ≤
        restrictedMass g S T.mass a b := by
  have hm : Measurable (fun h : History I => ENNReal.ofReal (T.normal (h 0))) :=
    ((T.normal_cont).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal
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
      rw [← ENNReal.ofReal_mul T.pos.le,T.normal_eq]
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

theorem covariance_le (i j : Fin 2) {a b : I} (ha : a ∉ S) (hb : b ∉ S) :
    ENNReal.ofReal |2 * T.covariance i j a b| ≤ restrictedMass g S T.mass a b := by
  rw [T.covariance_eq,abs_mul,abs_of_pos T.pos,ENNReal.ofReal_mul T.pos.le]
  exact (mul_le_mul_right (plane_abs (jump_symm (mask g S)) T.represents T.normal_cont
    (fun q _ _ => T.normal_pos q) a b (unit i) (unit j) (axis_norm i) (axis_norm j))
    _).trans (T.path_bound ha hb)

end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
