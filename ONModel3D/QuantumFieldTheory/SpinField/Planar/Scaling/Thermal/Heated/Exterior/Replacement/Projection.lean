module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Heat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.Tactic.Linarith

/-! # Critical-state prediction from the true exterior projection

First resample the small Euclidean ball, leaving the whole annular
observation untouched. A second update in the larger cube contracts
the second moment under the original free-boundary Gibbs state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

open Stress.Fixed.Construction (wallReading preservesWall_state gibbsAverage_tower)
open scoped InnerProductSpace

private theorem projected (hν : IsFreeBoundaryState betaChi ν) (k : ℕ)
    (G : C(SpinConfiguration 2,ℝ)) :
    wallReading ν G k ≤ ‖ContinuousMap.toLp 2 ν.toMeasure ℝ G‖ := by
  have hL : MemLp G 2 ν.toMeasure := G.continuous.memLp_of_hasCompactSupport
    (.of_compactSpace _)
  obtain ⟨hm,he⟩ := (preservesWall_state hν k).memLp hL
  have hh := Stiffness.Stem.sq_integral_le hm.abs
  simp only [Pi.abs_apply,sq_abs] at hh
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,← sq]
  exact hh.trans he

variable {a : ℝ} {n : ℕ} {F : Bond.Test}

private theorem nested (hl : 16 < a * (n:ℝ)) :
    Bond.ball (Bond.width a n) ⊆ box (⌊a * (n:ℝ)⌋₊ - 1) := by
  have hi : ⌈Bond.width a n⌉₊ + 1 ≤ ⌊a * (n:ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    have ht := Nat.ceil_lt_add_one (show 0 ≤ Bond.width a n from by unfold Bond.width; linarith)
    unfold Bond.width at ht ⊢
    linarith
  exact (Finset.filter_subset _ _).trans (Critical.Cut.box_subset (by omega))

theorem from_wall (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    {n : ℕ} (hn : 0 < n) (hl : 16 < a * (n:ℝ)) (hF : Bond.Annular a F) :
    wallReading ν (residual ν hS p n hn 0 F) ⌊a * (n:ℝ)⌋₊ ≤
      ‖-(Unit.p ν n)⁻¹ • Bond.P ν (Bond.width a n) 0 -
        Bond.read ν hS p (reciprocal n hn) F‖ := by
  let G := Bond.sample ν hS p (reciprocal n hn) F
  let t := -(Unit.p ν n)⁻¹
  let H : C(SpinConfiguration 2,ℝ) := t • Unit.U ν 0 - G
  let W : C(SpinConfiguration 2,ℝ) := t • Bond.wall ν (Bond.width a n) 0 - G
  have hH : residual ν hS p n hn 0 F = H := by
    funext σ
    simp only [residual,H,t,G,Unit.U,ContinuousMap.sub_apply,ContinuousMap.const_apply,
      ContinuousMap.smul_apply,smul_eq_mul,neg_mul,← mul_neg,neg_sub]
  have hW : gibbsAverage (Bond.ball (Bond.width a n)) H = W := by
    funext σ
    rw [gibbsAverage_finite H.continuous.measurable,← integral_patternLaw]
    change _ = t * Bond.wall ν (Bond.width a n) 0 σ - G σ
    rw [Bond.wall_origin,resample,← integral_patternLaw]
    have hG (η : Pattern 2 (Bond.ball (Bond.width a n))) :
        G (fillRegion _ σ η) = G σ := Bond.sample_near ν hS p hn hF le_rfl σ η
    simp only [H,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,hG]
    have hi : Continuous (fun η => Unit.U ν 0 (fillRegion (Bond.ball (Bond.width a n)) σ η)) :=
      (Unit.U ν 0).continuous.comp (continuous_fill _ σ)
    rw [integral_sub ((hi.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul t)
      (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]
  rw [hH,wallReading,← gibbsAverage_tower (nested hl)
    (IsBoundedObservable.of_continuous H.continuous),hW]
  have hh := projected hν ⌊a * (n:ℝ)⌋₊ W
  change wallReading ν W ⌊a * (n:ℝ)⌋₊ ≤
    ‖t • ContinuousMap.toLp 2 ν.toMeasure ℝ (Bond.wall ν (Bond.width a n) 0) -
      ContinuousMap.toLp 2 ν.toMeasure ℝ G‖
  simpa only [W,map_sub,map_smul] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
