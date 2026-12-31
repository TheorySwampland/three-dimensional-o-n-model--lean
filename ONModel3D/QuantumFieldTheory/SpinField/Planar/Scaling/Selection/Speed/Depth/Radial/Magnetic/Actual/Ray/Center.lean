module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Center

/-! The central finite predictor and the detector on the common
test space define the same calibration in every positive degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray

open Finset Reference Meet.Reading Meet.Weight
open Recovery.Letter (Word)
open Word.Arm (Sampling)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {k s N : ℕ}
    (u : Sampling X k) (F : X → Reverse.Row A s)
    (D : Detector A X) (hN : D.sites ⊆ box N) (hs : N ≤ s)

theorem crop_word (x : Word A N) :
    Reverse.crop s ((Test.tests A).word (box N) x) = Reverse.lift hs (Sensor.point x) := by
  have he : (Test.tests A).expand (box N) (Sensor.point x) =
      (Test.tests A).word (box N) x := by
    simp [Tests.expand,Sensor.point,ite_smul]
  rw [← he,Reverse.crop_local hs]

theorem center (G : Reverse.Row A s) :
    (Test.tests A).cylinders.operator D (Reverse.extend G) = Reverse.center D hN hs G := by
  rw [Meet.Detection.Cylinders.operator_apply,Detector.eval,Reverse.center_apply]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := project (A := A) hN)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  change Reverse.extend G ((Test.tests A).word D.sites y) • _ = _
  rw [(Test.tests A).split D.sites (box N) hN y,map_sum,sum_smul]
  refine sum_congr rfl fun x hx => ?_
  rw [Reverse.extend_apply,crop_word hs,(mem_filter.mp hx).2]

theorem calibrated
    (hg : ∀ f, ∃ p : Coeff X ℝ k, ∀ x, p (fun _ => x) = F x f)
    (hc : ∀ x, Reverse.center D hN hs (F x) = if k = 1 then x else 0)
    (hk : 0 < k) (v : Fin k → X) :
    (Test.tests A).cylinders.operator D (restore u F v) =
      FormalMultilinearSeries.id ℝ X 0 k v := by
  by_cases he : k = 1
  · subst k
    have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim _ _)
    rw [hv,restore_diagonal _ _ hg,center D hN hs,hc,ite_eq_left rfl,
      FormalMultilinearSeries.id_apply_one]
  rw [FormalMultilinearSeries.id_apply_of_one_lt _ _ _ (by omega : 1 < k),restore,
    _root_.sum_apply,map_sum]
  exact sum_eq_zero fun i _ => by
    rw [ContinuousMultilinearMap.smulRight_apply,map_smul,center D hN hs,hc,ite_eq_right he,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray
end
