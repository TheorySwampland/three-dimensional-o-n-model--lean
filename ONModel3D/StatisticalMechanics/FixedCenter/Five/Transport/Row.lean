module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Area
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Minor
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Jacobians of coordinatewise maxima and minima, separating the finitely
many sets on which the selection of rows is constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set Matrix Linear
open scoped Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set (ι → ℝ)}
  {T U : (ι → ℝ) → ι → ℝ} {B : (ι → ℝ) → Set ι}
local notation "E" => (ι → ℝ)

private theorem row_deriv (hT : ∀ x ∈ S, DifferentiableAt ℝ T x)
    (he : ∀ x ∈ S, ∀ i, (i ∈ B x → U x i = T x i) ∧ (i ∉ B x → U x i = x i))
    (b : Set ι) {x : E} (hx : x ∈ S ∩ {u | B u = b}) :
    HasFDerivWithinAt U (linear (rowMix (B x) (jac T x))) (S ∩ {u | B u = b}) x := by
  classical
  rw [show B x = b from hx.2]
  refine hasFDerivWithinAt_pi'.mpr fun i => ?_
  by_cases hi : i ∈ b
  · have e : (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).comp (linear (rowMix b (jac T x))) =
        (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).comp (linear (jac T x)) := by
      ext v
      simp [linear_apply, mulVec_apply, dotProduct, rowMix_apply, hi, Matrix.row]
    rw [e]
    exact (hasFDerivAt_pi'.mp (hasFDerivAt_jac (hT x hx.1)) i).hasFDerivWithinAt.congr'
      (fun y hy => (he y hy.1 i).1 (by rw [show B y = b from hy.2]; exact hi)) hx
  · have e : (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).comp (linear (rowMix b (jac T x))) =
        (ContinuousLinearMap.proj i : E →L[ℝ] ℝ) := by
      ext v
      simp [linear_apply, mulVec_apply, dotProduct, rowMix_apply, hi, Matrix.row, Matrix.one_apply]
    rw [e]
    exact (hasFDerivAt_apply i x).hasFDerivWithinAt.congr'
      (fun y hy => (he y hy.1 i).2 (by rw [show B y = b from hy.2]; exact hi)) hx

theorem area_rows (hS : MeasurableSet S) (hT : ∀ x ∈ S, DifferentiableAt ℝ T x)
    (hU : InjOn U S) (hB : ∀ i, MeasurableSet {x | i ∈ B x})
    (he : ∀ x ∈ S, ∀ i, (i ∈ B x → U x i = T x i) ∧ (i ∉ B x → U x i = x i)) :
    Area S U (fun x => (rowMix (B x) (jac T x)).det) := by
  classical
  let R := fun b => S ∩ {u | B u = b}
  have hm (b : Set ι) : MeasurableSet (R b) := by
    have e : {u | B u = b} = ⋂ i, {u | i ∈ B u ↔ i ∈ b} := by
      ext x
      simp [Set.ext_iff]
    unfold R
    rw [e]
    refine hS.inter (MeasurableSet.iInter fun i => ?_)
    by_cases hi : i ∈ b
    · simpa [hi] using hB i
    · simpa [hi, Set.compl_ofPred] using (hB i).compl
  have e : S = ⋃ b, R b := by ext x; simp [R]
  refine area_of_partition hU e hm ?_ ?_
  · intro b b' h
    exact disjoint_left.mpr fun x hx hx' => h
      ((show B x = b from hx.2).symm.trans (show B x = b' from hx'.2))
  · intro b
    exact area_of_deriv (hm b) (hU.mono inter_subset_left)
      (fun _ hx => row_deriv hT he b hx)

/-- Coordinates for which the maximum takes a row of the transport map. -/
def raised (T : E → E) (x : E) : Set ι := {i | x i < T x i}

omit [Fintype ι] [DecidableEq ι] in
theorem measurableSet_raised (hT : Measurable T) (i : ι) :
    MeasurableSet {x | i ∈ raised T x} :=
  measurableSet_lt (measurable_pi_apply i) ((measurable_pi_apply i).comp hT)

theorem area_sup (hS : MeasurableSet S) (hm : Measurable T)
    (hT : ∀ x ∈ S, DifferentiableAt ℝ T x) (hU : InjOn (fun x => x ⊔ T x) S) :
    Area S (fun x => x ⊔ T x) (fun x => (rowMix (raised T x) (jac T x)).det) :=
  area_rows hS hT hU (measurableSet_raised hm) fun _ _ _ =>
    ⟨fun h => max_eq_right (le_of_lt h), fun h => max_eq_left (le_of_not_gt h)⟩

theorem area_inf (hS : MeasurableSet S) (hm : Measurable T)
    (hT : ∀ x ∈ S, DifferentiableAt ℝ T x) (hW : InjOn (fun x => x ⊓ T x) S) :
    Area S (fun x => x ⊓ T x) (fun x => (rowMix (raised T x)ᶜ (jac T x)).det) :=
  area_rows hS hT hW (B := fun x => (raised T x)ᶜ)
    (fun i => (measurableSet_raised hm i).compl) fun _ _ _ =>
    ⟨fun h => min_eq_right (le_of_not_gt h),
      fun h => min_eq_left (le_of_lt (not_not.mp h))⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
