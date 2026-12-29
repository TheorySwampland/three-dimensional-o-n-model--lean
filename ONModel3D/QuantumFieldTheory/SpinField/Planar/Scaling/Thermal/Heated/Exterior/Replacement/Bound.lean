module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! Prediction on the larger box after projection in the inner
sphere. Truncate both scalar readings before changing measure.
Only the projected bond has a tail to be restored. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}

open Stress.Fixed.Construction
open StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace

variable {a T ε : ℝ} {F : Bond.Test} {n : ℕ}

def wallHeat (ν : Bond.State) (n : ℕ) (a : ℝ) : C(SpinConfiguration 2,ℝ) :=
  -(Unit.p ν n)⁻¹ • Bond.wall ν (Bond.width a n) 0

private theorem span_radius (ha : 16 < a * (n:ℝ)) :
    ⌈Bond.width a n⌉₊ + 1 ≤ ⌊a * (n:ℝ)⌋₊ := by
  refine Nat.le_floor ?_
  push_cast
  have h := Nat.ceil_lt_add_one (show 0 ≤ Bond.width a n from by unfold Bond.width; linarith)
  unfold Bond.width at h ⊢
  linarith

theorem wall_support (ν : Bond.State) (ha : 16 < a * (n:ℝ)) :
    DependsOn (wallHeat ν n a) (box ⌊a * (n:ℝ)⌋₊ : Set Site) := by
  have hr : 1 < Bond.width a n := by unfold Bond.width; linarith
  have hk : Bond.ball (Bond.width a n) ⊆ box ⌈Bond.width a n⌉₊ := Finset.filter_subset ..
  have he := span_radius ha
  have hw := Bond.wall_depends ν hr 0
  rw [Bond.move_zero] at hw
  refine fun σ τ h => congrArg (fun x => -(Unit.p ν n)⁻¹ * x) (hw (fun x hx => h _ ?_))
  exact Critical.Cut.box_subset he ((Critical.Activation.neighborhood_box _)
    ((show StatisticalMechanics.neighborhood (Bond.ball (Bond.width a n)) ⊆
      StatisticalMechanics.neighborhood (box ⌈Bond.width a n⌉₊) from
        Finset.union_subset_union hk (Finset.union_subset_union
        (Finset.image_subset_image (incident_mono hk)) (Finset.image_subset_image (incident_mono hk)))) (Finset.mem_sdiff.mp hx).1))

theorem deviation_integral (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (hn : 0 < n) (a : ℝ) (F : Bond.Test) :
    (∫ σ, |wallHeat ν n a σ - Bond.sample ν hS p (reciprocal n hn) F σ| ∂ν.toMeasure) ≤
      deviation ν hS p n hn a F := by
  let W := wallHeat ν n a - Bond.sample ν hS p (reciprocal n hn) F
  have hW : MemLp W 2 ν.toMeasure := W.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h := StatisticalMechanics.Stiffness.Stem.sq_integral_le hW.abs
  simp only [Pi.abs_apply,sq_abs] at h
  have ht : ContinuousMap.toLp 2 ν.toMeasure ℝ W =
      -(Unit.p ν n)⁻¹ • Bond.P ν (Bond.width a n) 0 -
        Bond.read ν hS p (reciprocal n hn) F := by
    unfold W wallHeat
    rw [map_sub,map_smul]
    rfl
  rw [deviation,← ht]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,← sq]
  exact h

theorem prediction_trim (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (hn : 0 < n) (ha : 16 < a * (n:ℝ)) (hF : Bond.Annular a F) (hT : 0 < T) :
    prediction (residual ν hS p n hn 0 (clipAnnular hT F)) ⌊a*(n:ℝ)⌋₊ ≤
      (∫ σ, max (|wallHeat ν n a σ| - T) 0 ∂(freeCube ⌊a*(n:ℝ)⌋₊).toMeasure) +
      ∫ σ, |trim T (wallHeat ν n a σ) -
        trim T (Bond.sample ν hS p (reciprocal n hn) F σ)| ∂(freeCube ⌊a*(n:ℝ)⌋₊).toMeasure := by
  let G := Bond.sample ν hS p (reciprocal n hn) (clipAnnular hT F)
  let t := -(Unit.p ν n)⁻¹
  let H : C(SpinConfiguration 2,ℝ) := t • Unit.U ν 0 - G
  let W : C(SpinConfiguration 2,ℝ) := wallHeat ν n a - G
  have hH : residual ν hS p n hn 0 (clipAnnular hT F) = H := by
    funext σ
    simp only [residual,H,t,G,Unit.U,ContinuousMap.sub_apply,ContinuousMap.const_apply,
      ContinuousMap.smul_apply,smul_eq_mul,neg_mul,← mul_neg,neg_sub]
  have hW : gibbsAverage (Bond.ball (Bond.width a n)) H = W := by
    funext σ
    rw [gibbsAverage_finite H.continuous.measurable,← integral_patternLaw]
    change _ = t * Bond.wall ν (Bond.width a n) 0 σ - G σ
    rw [Bond.wall_origin,resample,← integral_patternLaw]
    have hG (η : Pattern 2 (Bond.ball (Bond.width a n))) :
        G (fillRegion _ σ η) = G σ :=
      Bond.sample_near ν hS p hn (truncate_annular hF hT) le_rfl σ η
    simp only [H,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,hG]
    have hi : Continuous (fun η => Unit.U ν 0 (fillRegion (Bond.ball (Bond.width a n)) σ η)) :=
      (Unit.U ν 0).continuous.comp (continuous_fill _ σ)
    rw [integral_sub ((hi.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul t)
      (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]
  have hr : 0 < ⌊a*(n:ℝ)⌋₊ := Nat.floor_pos.mpr (by linarith)
  have he : Bond.ball (Bond.width a n) ⊆ box (⌊a*(n:ℝ)⌋₊ - 1) := by
    have hle := span_radius ha
    exact (Finset.filter_subset ..).trans (Critical.Cut.box_subset (by omega))
  rw [hH,prediction_wall H.continuous.measurable,
    ← gibbsAverage_tower he (.of_continuous H.continuous),hW,
    ← prediction_wall W.continuous.measurable]
  have hW' := W.continuous.integrable_of_hasCompactSupport
    (μ := (freeCube ⌊a*(n:ℝ)⌋₊).toMeasure) (.of_compactSpace _)
  refine (prediction_le_integral hr W.continuous.measurable hW').trans ?_
  have hm : Continuous (fun σ => trim T (wallHeat ν n a σ)) :=
    continuous_const.max (continuous_const.min (wallHeat ν n a).continuous)
  have ht := ((wallHeat ν n a).continuous.abs.sub (continuous_const (y := T))).max
    (continuous_const (y := (0:ℝ)))
  change _ ≤ _ + ∫ σ, |trim T (wallHeat ν n a σ) - G σ|
    ∂(freeCube ⌊a*(n:ℝ)⌋₊).toMeasure
  refine le_trans ?_ (integral_add
    (ht.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hm.sub G.continuous).abs.integrable_of_hasCompactSupport (.of_compactSpace _))).le
  refine integral_mono hW'.abs ((ht.add (hm.sub G.continuous).abs).integrable_of_hasCompactSupport
    (.of_compactSpace _)) fun σ => ?_
  change |wallHeat ν n a σ - G σ| ≤ max (|wallHeat ν n a σ| - T) 0 + |trim T (wallHeat ν n a σ) - G σ|
  rw [← trim_error hT]
  exact abs_sub_le (wallHeat ν n a σ) (trim T (wallHeat ν n a σ)) (G σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
