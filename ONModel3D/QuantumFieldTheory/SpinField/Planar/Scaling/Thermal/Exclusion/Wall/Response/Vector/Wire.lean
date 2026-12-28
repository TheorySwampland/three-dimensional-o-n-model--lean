module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! The whole exterior of the open cube and the closed inner cube
are wired to distinct roots. The outer ambient box is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open Stress.Fixed.Construction (freeCube)
open Ring.Endpoint (spin)
open Length.Weak (left mem_left)
open FixedCenter.Four
open scoped ComplexConjugate

def outside (m N : ℕ) : Finset ↥(box N) := Finset.univ \ left (m-1) N

theorem outside_iff {m N : ℕ} {x : ↥(box N)} : x ∈ outside m N ↔ x.val ∉ box (m-1) := by
  simp [outside]

def wiring (l m N : ℕ) := Ring.Patch.root (outside m N) (left l N)

def score (l m N : ℕ) :=
  Ring.Patch.τ (freeGraph betaChi_pos.le (box N)) (outside m N) (left l N)

theorem score_nonneg (l m N : ℕ) : 0 ≤ score l m N :=
  Ring.Patch.nonneg _ _ _

theorem score_le (l m N : ℕ) : score l m N ≤ 1 :=
  Ring.Patch.le_one _ _ _

theorem cube_integral {m : ℕ} {F : SpinConfiguration 2 → ℝ}
    (hc : Continuous F) (hs : DependsOn F (box m : Set Site)) :
    let g := freeGraph betaChi_pos.le (box (4*m))
    (∫ σ, F σ ∂(freeCube m).toMeasure) =
      ∫ z, F (spin (box (4*m)) z) ∂Word.law g.charge g.coupling := by
  intro g
  rw [Word.integral_law]
  refine Eq.trans ?_ (Ring.Star.free_average betaChi_pos.le _ hc)
  rw [freeCube, XY.freeLaw, volumeLaw, volumeLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, integral_map
      (continuous_fill _ _).measurable.aemeasurable hc.aestronglyMeasurable,
    integral_map (continuous_fill _ _).measurable.aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun η => hs ?_)
  intro y hy
  have hh := Cut.box_subset (by omega : m ≤ 4*m) hy
  simp only [fillRegion, dite_eq_left hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
