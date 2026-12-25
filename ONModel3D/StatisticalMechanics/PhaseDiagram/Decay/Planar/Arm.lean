module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Outer
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite-scale single-arm steps (7) of xy/endpoint.md. The near step
holds at every outer scale whose fourth-moment gap is below a threshold
depending on the span, while its constant is chosen before the span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar

open MeasureTheory
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.NonGaussian
open Budget (dyadicLog)
open Threshold (axialLog visitLog axialRatio visitRatio)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {P : Site → ℝ} {δ : ℝ}

theorem deficit_nonneg (hν : IsFreeBoundaryState β ν) (o z x y : Site) :
    0 ≤ Bridge.deficit ν o z x y := by
  rw [free_unique hν Threshold.free_boundary]
  exact Bridge.deficit_nonneg Threshold.beta_pos.le o z x y

theorem sum_deficit_gap (hν : IsFreeBoundaryState β ν) (R : ℕ) :
    (∑ o ∈ box R, ∑ z ∈ box R, ∑ x ∈ box R, ∑ y ∈ box R, Bridge.deficit ν o z x y) =
      2 * Charge.variance ν R ^ 2 * Charge.gap ν R := by
  have hv := (Charge.variance_pos hν R).ne'
  rw [Charge.sum_deficit hν,Charge.gap,Charge.integral_window_fourth hν]
  field_simp

theorem sum_deficit_mono (hν : IsFreeBoundaryState β ν) {r R : ℕ} (h : r ≤ R) :
    (∑ o ∈ box r, ∑ z ∈ box r, ∑ x ∈ box r, ∑ y ∈ box r, Bridge.deficit ν o z x y) ≤
      ∑ o ∈ box R, ∑ z ∈ box R, ∑ x ∈ box R, ∑ y ∈ box R, Bridge.deficit ν o z x y := by
  have hs := Critical.Cut.box_subset h
  have hn := deficit_nonneg hν
  refine (Finset.sum_le_sum fun o _ => (Finset.sum_le_sum fun z _ =>
    (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hs
      fun y _ _ => hn o z x y).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ =>
      Finset.sum_nonneg fun y _ => hn o z x y)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun z _ _ =>
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hn o z x y)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun o _ _ => Finset.sum_nonneg fun z _ =>
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hn o z x y)

/-- The total deficit in the triple box is controlled by the gap of the
enclosing dyadic box, in the normalization of the inner radius. -/
theorem deficit_le_gap (hν : IsFreeBoundaryState β ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R →
      (∑ o ∈ box (3*R), ∑ z ∈ box (3*R), ∑ x ∈ box (3*R), ∑ y ∈ box (3*R),
        Bridge.deficit ν o z x y) / ((R:ℝ)^3 * boxSum ν R)^2 ≤ K * Charge.gap ν (4*R) := by
  obtain ⟨C,hC,h⟩ := Charge.Lower.variance_upper hν
  have hs := Critical.slidingConstant_pos
  let A := C * 9^3 * (Critical.slidingConstant * 16)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨2*A^2,by positivity,fun R hR => ?_⟩
  have hX := Threshold.boxSum_pos hν R
  have hX' := Threshold.boxSum_pos hν (4*R)
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hcard : ((box (4*R)).card : ℝ) ≤ 9^3 * (R:ℝ)^3 := by
    rw [Pressure.box_card,← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hR']) 3
  have hscale : boxSum ν (4*R) ≤ Critical.slidingConstant * 16 * boxSum ν R := by
    have ht := Threshold.boxSum_scale hν hR (show R ≤ 4*R by omega)
    rw [div_le_iff₀ (by positivity)] at ht
    refine ht.trans_eq ?_
    push_cast
    field_simp
    norm_num
  have hv : Charge.variance ν (4*R) ≤ A * ((R:ℝ)^3 * boxSum ν R) := by
    refine (h (4*R) (by omega)).trans ?_
    calc
      _ ≤ C * (9^3 * (R:ℝ)^3) * (Critical.slidingConstant * 16 * boxSum ν R) := by gcongr
      _ = _ := by unfold A; ring
  rw [div_le_iff₀ (by positivity)]
  refine (sum_deficit_mono hν (show 3*R ≤ 4*R by omega)).trans ?_
  rw [sum_deficit_gap hν]
  have hg := Charge.gap_nonneg hν (4*R)
  have hp := (Charge.variance_pos hν (4*R)).le
  calc
    _ ≤ 2 * (A * ((R:ℝ)^3 * boxSum ν R))^2 * Charge.gap ν (4*R) := by gcongr
    _ = _ := by ring

/-- The near step with the constant fixed before the span. -/
theorem near_gap (hν : IsFreeBoundaryState β ν) (hP : Bridge.Arm.IsVisit β P) (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ M : ℕ, 0 < M → ∃ ζ : ℝ, 0 < ζ ∧ ∃ B : ℕ, ∀ i j : ℕ,
      B ≤ i → i < j → j ≤ i + M → ArmLoss.Good (dyadicLog (boxSum ν)) δ j →
        Charge.gap ν (2^(j+2)) ≤ ζ →
          k * visitRatio ν P (2^i) ≤ axialRatio ν P (2^j) := by
  obtain ⟨k,hk,h⟩ := Threshold.Step.near_of_deficit hν hP (Threshold.directed_window hν) hδ
  obtain ⟨K,hK,hgap⟩ := deficit_le_gap hν
  refine ⟨k,hk,fun M _ => ?_⟩
  obtain ⟨η,hη,B,hB⟩ := h M
  refine ⟨η/(2*K),by positivity,B,fun i j hi hij hm hj hg => hB i j hi hij hm hj ?_⟩
  have ht := hgap (2^j) (by positivity)
  rw [show 4*2^j = 2^(j+2) by ring] at ht
  refine (ht.trans (mul_le_mul_of_nonneg_left hg hK.le)).trans_lt ?_
  rw [show K * (η/(2*K)) = η/2 by field_simp]
  exact half_lt_self hη

/-- All three single-arm comparisons with one constant. Only the threshold of
the gap and the first admissible scale depend on the span. -/
theorem local_step (hν : IsFreeBoundaryState β ν) (hP : Bridge.Arm.IsVisit β P) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ j, ArmLoss.Good (dyadicLog (boxSum ν)) δ j →
        axialLog ν P j - visitLog ν P j ≤ C) ∧
      (∀ u v : ℕ, u < v → ArmLoss.Good (dyadicLog (boxSum ν)) δ v →
        visitLog ν P u - axialLog ν P v ≤ (v:ℝ) - u + C) ∧
      ∀ M : ℕ, 0 < M → ∃ ζ : ℝ, 0 < ζ ∧ ∃ B : ℕ, ∀ u v : ℕ, B ≤ u → u < v → v ≤ u + M →
        ArmLoss.Good (dyadicLog (boxSum ν)) δ v → Charge.gap ν (2^(v+2)) ≤ ζ →
          visitLog ν P u - axialLog ν P v ≤ C :=
  Threshold.Step.of_local hν hP.pos hδ (e := fun v => Charge.gap ν (2^(v+2)))
    (Threshold.Step.far hν hP (Threshold.directed_window hν) hδ) (near_gap hν hP hδ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar
end
