module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import MaximalCorrelation.TwoBlock

/-! A first resampling in a row preserves the wall prediction and the
mirror pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Shell
open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction
open StatisticalMechanics (free_isGibbs)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {n r : ℕ}

theorem prediction_resample (hX : IsBoundedObservable X) (hr : r < n) :
    prediction β (gibbsAverage β (box r) X) n = prediction β X n := by
  rw [prediction_wall (bounded_update hX _).1, prediction_wall hX.1,
    gibbsAverage_tower (Cut.box_subset (by omega)) hX]

theorem integral_flip (hν : Row β ν) (i : Fin 3) (t : ℤ)
    (hX : Measurable X) :
    (∫ σ, X (σ ∘ axisReflection i t) ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure := by
  have hm := (Normal.axis i).mirror_preserving hν.reflected t
  have hi := integral_map hm.aemeasurable hX.aestronglyMeasurable
  rw [hm.map_eq] at hi
  simpa only [Normal.axis_mirror] using! hi.symm

theorem flip_swap (hν : Row β ν) (i : Fin 3) (t : ℤ)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    (∫ σ, X σ * Y (σ ∘ axisReflection i t) ∂ν.toMeasure) =
      ∫ σ, Y σ * X (σ ∘ axisReflection i t) ∂ν.toMeasure := by
  have he (σ : SpinConfiguration 2) : (σ ∘ axisReflection i t) ∘ axisReflection i t = σ := by
    funext x
    simp [axisReflection]
  rw [← integral_flip hν i t (hX.mul (flip_bounded hY i t)).1]
  simp only [he, mul_comm]

theorem flip_resample_left (hν : Row β ν) (hr : r < n)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hs : DependsOn Y (box (r + 1) : Set Site)) :
    (∫ σ, gibbsAverage β (box r) X σ * Y (σ ∘ axisReflection 2 (2 * n)) ∂ν.toMeasure) =
      ∫ σ, X σ * Y (σ ∘ axisReflection 2 (2 * n)) ∂ν.toMeasure := by
  refine integral_gibbsAverage_mul (hν.gibbs) hX (flip_bounded hY _ _) ?_
  intro σ η
  apply hs
  intro x hx
  have hn : axisReflection 2 (2 * n) x ∉ box r := by
    intro hu
    have h₁ := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 2)).2
    have h₂ := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu 2)).2
    simp only [axisReflection, Function.update_self] at h₂
    omega
  simp only [Function.comp_apply, fillRegion, dite_eq_right hn]

theorem mirror_resample (hν : Row β ν) (hr : r < n)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) :
    mirror ν (gibbsAverage β (box r) X) n = mirror ν X n := by
  have hs' : DependsOn X (box (r + 1) : Set Site) :=
    hs.mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.le_succ _)))
  have hq : DependsOn (gibbsAverage β (box r) X) (box (r + 1) : Set Site) := by
    have hu := wall_dependsOn (β := β) (Nat.succ_pos r) hX.1 hs'
    exact hu.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  rw [mirror, mirror, flip_resample_left hν hr hX (bounded_update hX _) hq,
    flip_swap hν _ _ hX (bounded_update hX _), flip_resample_left hν hr hX hX hs']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
