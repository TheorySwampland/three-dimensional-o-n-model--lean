module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Free

/-! Bound the outer prediction of a signed product by the inner
predictions in their own free cubes. Inactive singleton factors are
bounded pointwise only after the Gibbs tower has been evaluated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Critical Finset MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate Prediction

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} {z : I → Site}
  {r : I → ℕ} {F : I → Observable} {s : Finset I} {Y : I → ℝ} {C : ℝ}

omit [Fintype I] in
private theorem active (hm : Inside m z r) (hC : 0 < C)
    (hc : ∀ i ∈ s, Cost betaChi (box (4 * r i)) (box (r i)) (cubeWall (4 * r i)) C)
    (hz : Clear z r s) (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (max 1 (r i)) : Set Site))
    (ha : ∀ i ∈ s, C * prediction (F i) (r i) ≤ Y i) :
    (∫ σ, ∏ i ∈ s, |Prediction.project r F s i (shift (z i) σ)| ∂(freeCube m).toMeasure) ≤ ∏ i ∈ s, Y i := by
  have hr (i : ↥s) : 0 < r i := (hz i i.property).1
  have hp : Prediction.Apart (fun i : ↥s => z i) (fun i => r i) := by
    intro i j hij
    have h := (hz _ i.property).2 _ (fun e => hij (Subtype.ext e))
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) h
  have he (i : ↥s) : Prediction.project r F s i = gibbsAverage (box (r i - 1)) (F i) :=
    ite_eq_left i.property
  have hs (i : ↥s) : DependsOn (Prediction.project r F s i) (cubeWall (r i) : Set Site) := by
    rw [he]
    refine wall_dependsOn (hr i) (hF i).1 ?_
    simpa [max_eq_right (show 1 ≤ r i from hr i)] using hd i
  have hw := free_wall hC hr (fun i => hc _ i.property) hp (fun i => hm i)
    (fun i => bounded hF i) hs
  simp_rw [← prod_coe_sort s]
  refine hw.trans (prod_le_prod₀ (fun i _ => mul_nonneg hC.le
    (integral_nonneg fun _ => abs_nonneg _)) fun i _ => ?_)
  rw [he,← prediction_wall (hF i).1]
  exact ha i i.property

omit [Fintype I] [DecidableEq I] in
private theorem integrable_abs (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : I → Site) (hF : ∀ i, IsBoundedObservable (F i)) (s : Finset I) :
    Integrable (fun σ => ∏ i ∈ s, |F i (shift (z i) σ)|) ν.toMeasure := by
  have h := ((IsBoundedObservable.prod (fun i : ↥s => fun σ => F i (shift (z i) σ))
    (fun i => (hF i).translate (z i))).integrable ν).abs
  simp_rw [← prod_coe_sort s]
  simpa only [abs_prod] using h

theorem joint_estimate (h0 : 0 < m) (hm : Inside m z r) (hC : 0 < C)
    (hc : ∀ i ∈ s, Cost betaChi (box (4 * r i)) (box (r i)) (cubeWall (4 * r i)) C)
    (hz : Clear z r s) (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (max 1 (r i)) : Set Site))
    (hY : ∀ i, 0 ≤ Y i) (ha : ∀ i ∈ s, C * prediction (F i) (r i) ≤ Y i)
    (hi : ∀ i ∉ s, ∀ σ, |F i σ| ≤ Y i) :
    prediction (joint z F) m ≤ ∏ i, Y i := by
  have hp : ∀ i, IsBoundedObservable (Prediction.project r F s i) := bounded hF
  have he : prediction (joint z F) m =
      prediction (joint z (Prediction.project r F s)) m := by
    rw [prediction_wall (joint_bounded z hF).1,prediction_wall (joint_bounded z hp).1,
      tower hz (fun i _ => hm.move_le i (by omega)) hF hd]
  rw [he]
  refine (prediction_le_integral h0 (joint_bounded z hp).1
    ((joint_bounded z hp).integrable _)).trans ?_
  have hb := active hm hC hc hz hF hd ha
  unfold joint
  simp_rw [abs_prod]
  have hh (σ : SpinConfiguration 2) :
      (∏ i, |Prediction.project r F s i (shift (z i) σ)|) ≤
      (∏ i ∈ s, |Prediction.project r F s i (shift (z i) σ)|) * (∏ i ∈ sᶜ, Y i) := by
    rw [← prod_mul_prod_compl s]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun i hi' => ?_) (prod_nonneg fun _ _ => abs_nonneg _)
    rw [Prediction.project,ite_eq_right (mem_compl.mp hi')]
    exact hi _ (mem_compl.mp hi') _
  refine (integral_mono (integrable_abs (freeCube m) z hp univ)
    ((integrable_abs (freeCube m) z hp s).mul_const _) hh).trans ?_
  rw [integral_mul_const,← prod_mul_prod_compl s Y]
  exact mul_le_mul_of_nonneg_right hb (prod_nonneg fun i _ => hY i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
