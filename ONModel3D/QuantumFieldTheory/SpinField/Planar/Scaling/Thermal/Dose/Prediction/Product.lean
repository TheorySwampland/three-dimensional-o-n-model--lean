module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Project

/-! Mixed-radius product estimate with microscopic spectators.
Separation is only needed for pairs containing an active observation.
No factor depending on the ratio of two radii enters the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Critical Finset MeasureTheory NonGaussian QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {I : Type} [Fintype I] [DecidableEq I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : I → Site}
  {r : I → ℕ} {F : I → Observable} {s : Finset I} {Y : I → ℝ} {C : ℝ}

omit [Fintype I] in
private theorem active (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : ∀ i ∈ s, Cost betaChi (box (4 * r i)) (box (r i)) (cubeWall (4 * r i)) C)
    (hz : Clear z r s) (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (max 1 (r i)) : Set Site))
    (ha : ∀ i ∈ s, C * prediction (F i) (r i) ≤ Y i) :
    (∫ σ, ∏ i ∈ s, |project r F s i (translate (z i) σ)| ∂ν.toMeasure) ≤ ∏ i ∈ s, Y i := by
  have hr (i : ↥s) : 0 < r i := (hz i i.property).1
  have hp : Apart (fun i : ↥s => z i) (fun i => r i) := by
    intro i j hij
    have h := (hz _ i.property).2 _ (fun e => hij (Subtype.ext e))
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) h
  have he (i : ↥s) : project r F s i = gibbsAverage (box (r i - 1)) (F i) :=
    ite_eq_left i.property
  have hs (i : ↥s) : DependsOn (project r F s i) (cubeWall (r i) : Set Site) := by
    rw [he]
    refine wall_dependsOn (hr i) (hF i).1 ?_
    simpa [max_eq_right (show 1 ≤ r i from hr i)] using hd i
  have hw := wall hν hC hr (fun i => hc _ i.property) hp
    (fun i => bounded hF i) hs
  simp_rw [← prod_coe_sort s]
  refine hw.trans (prod_le_prod₀ (fun i _ => mul_nonneg hC.le
    (integral_nonneg fun _ => abs_nonneg _)) fun i _ => ?_)
  rw [he,← prediction_wall (hF i).1]
  exact ha i i.property

omit [Fintype I] [DecidableEq I] in
private theorem integrable_abs (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : I → Site) (hF : ∀ i, IsBoundedObservable (F i)) (s : Finset I) :
    Integrable (fun σ => ∏ i ∈ s, |F i (translate (z i) σ)|) ν.toMeasure := by
  have h := ((IsBoundedObservable.prod (fun i : ↥s => fun σ => F i (translate (z i) σ))
    (fun i => (hF i).translate (z i))).integrable ν).abs
  simp_rw [← prod_coe_sort s]
  simpa only [abs_prod] using h

theorem product (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : ∀ i ∈ s, Cost betaChi (box (4 * r i)) (box (r i)) (cubeWall (4 * r i)) C)
    (hz : Clear z r s) (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (max 1 (r i)) : Set Site))
    (hY : ∀ i, 0 ≤ Y i) (ha : ∀ i ∈ s, C * prediction (F i) (r i) ≤ Y i)
    (hi : ∀ i ∉ s, ∀ σ, |F i σ| ≤ Y i) :
    |∫ σ, ∏ i, F i (translate (z i) σ) ∂ν.toMeasure| ≤ ∏ i, Y i := by
  rw [integral_project hν hz hF hd]
  have hb := active hν hC hc hz hF hd ha
  refine abs_integral_le_integral_abs.trans ?_
  simp_rw [abs_prod]
  have h : ∀ i, IsBoundedObservable (project r F s i) := bounded hF
  have hh (σ : SpinConfiguration 2) :
      (∏ i, |project r F s i (translate (z i) σ)|) ≤
      (∏ i ∈ s, |project r F s i (translate (z i) σ)|) * (∏ i ∈ sᶜ, Y i) := by
    rw [← prod_mul_prod_compl s]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun i hi' => ?_) (prod_nonneg fun _ _ => abs_nonneg _)
    rw [project,ite_eq_right (mem_compl.mp hi')]
    exact hi _ (mem_compl.mp hi') _
  refine (integral_mono (integrable_abs ν z h univ)
    ((integrable_abs ν z h s).mul_const _) hh).trans ?_
  rw [integral_mul_const,← prod_mul_prod_compl s Y]
  exact mul_le_mul_of_nonneg_right hb (prod_nonneg fun i _ => hY i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
