module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Sensor
public import Mathlib.Analysis.Normed.Operator.Asymptotics
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
import ONModel3D.StatisticalMechanics.Cylinder

/-! The error of a finite detector is controlled by the word errors
on any box containing its sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Asymptotics Filter Finset MeasureTheory Reference Meet.Reading
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} {X : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem detector_box_sub (D : Detector A X) {N : ℕ} (hN : D.sites ⊆ box N)
    (p q : Letters A) :
    D.read p - D.read q = ∑ v : Word A N,
      (entries p (box N) v - entries q (box N) v) • D.test (project hN v) := by
  simp only [Detector.read, Detector.eval, ← sum_sub_distrib, ← sub_smul]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := project (A := A) hN)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [← signed_fiber p q hN x, sum_smul]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

theorem detector_bound (D : Detector A X) : ∃ C > (0 : ℝ), ∀ {p q : Letters A} {ε : ℝ},
    0 ≤ ε → (∀ N (v : Word A N), |entries p (box N) v - entries q (box N) v| ≤ (box N).card * ε) →
    ‖D.read p - D.read q‖ ≤ C * ε := by
  obtain ⟨N, hN⟩ := (StatisticalMechanics.eventually_subset_box D.sites).exists
  let c (v : Word A N) : ℝ := (box N).card * ‖D.test (project hN v)‖
  refine ⟨1 + ∑ v, c v, by positivity, ?_⟩
  intro p q ε hε h
  rw [detector_box_sub D hN]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ v, c v * ε := by
      apply sum_le_sum
      intro v _
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (h N v) (norm_nonneg _)).trans_eq
        (mul_right_comm _ _ _)
    _ = (∑ v, c v) * ε := (sum_mul _ _ _).symm
    _ ≤ (1 + ∑ v, c v) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hε

theorem detector_bigO {ι : Type*} {l : Filter ι} {w : ι → ℝ} {p q : ι → Letters A}
    (D : Detector A X)
    (h : ∀ N (v : Word A N), (fun i => entries (p i) (box N) v - entries (q i) (box N) v) =O[l] w) :
    (fun i => D.read (p i) - D.read (q i)) =O[l] w := by
  obtain ⟨N, hN⟩ := (StatisticalMechanics.eventually_subset_box D.sites).exists
  simp_rw [detector_box_sub D hN]
  refine IsBigO.fun_sum (A := fun (v : Word A N) i =>
    (entries (p i) (box N) v - entries (q i) (box N) v) • D.test (project hN v)) ?_
  intro v _
  exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (D.test (project hN v))).isBigO_comp _ l).trans (h N v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
