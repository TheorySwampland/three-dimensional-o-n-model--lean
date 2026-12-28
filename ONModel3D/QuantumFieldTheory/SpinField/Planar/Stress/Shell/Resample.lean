module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import MaximalCorrelation.TwoBlock

/-!
# A first resampling preserves all later readings

The wall prediction follows from consistency. For the mirror pairing
one resampling on each side is justified by the free Gibbs law and
its reflection symmetry.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open Construction
open StatisticalMechanics (free_isGibbs)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {n r : ℕ}

theorem prediction_resample (hX : IsBoundedObservable X) (hr : r < n) :
    prediction (gibbsAverage (box r) X) n = prediction X n := by
  rw [prediction_wall (hX.gibbsAverage _).1, prediction_wall hX.1,
    gibbsAverage_tower (Cut.box_subset (by omega)) hX]

theorem integral_flip (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (t : ℤ)
    (hX : Measurable X) :
    (∫ σ, X (σ ∘ axisReflection i t) ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure := by
  have hm := (Normal.axis i).mirror_preserving (Threshold.reflected hν).1 t
  have hi := integral_map hm.aemeasurable hX.aestronglyMeasurable
  rw [hm.map_eq] at hi
  simpa only [Normal.axis_mirror] using! hi.symm

theorem flip_bounded (hX : IsBoundedObservable X) (i : Fin 3) (t : ℤ) :
    IsBoundedObservable (fun σ => X (σ ∘ axisReflection i t)) := by
  obtain ⟨C, hC⟩ := hX.2
  exact ⟨hX.1.comp (Measurable.of_eval fun x => measurable_pi_apply _), C, fun σ => hC _⟩

theorem flip_swap (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (t : ℤ)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    (∫ σ, X σ * Y (σ ∘ axisReflection i t) ∂ν.toMeasure) =
      ∫ σ, Y σ * X (σ ∘ axisReflection i t) ∂ν.toMeasure := by
  have he (σ : SpinConfiguration 2) : (σ ∘ axisReflection i t) ∘ axisReflection i t = σ := by
    funext x
    simp [axisReflection]
  rw [← integral_flip hν i t (hX.mul (flip_bounded hY i t)).1]
  simp only [he, mul_comm]

theorem flip_resample_left (hν : IsFreeBoundaryState betaChi ν) (hr : r < n)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hs : DependsOn Y (box (r + 1) : Set Site)) :
    (∫ σ, gibbsAverage (box r) X σ * Y (σ ∘ axisReflection 2 (2 * n)) ∂ν.toMeasure) =
      ∫ σ, X σ * Y (σ ∘ axisReflection 2 (2 * n)) ∂ν.toMeasure := by
  refine integral_gibbsAverage_mul (free_isGibbs hν) hX (flip_bounded hY _ _) ?_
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

theorem mirror_resample (hν : IsFreeBoundaryState betaChi ν) (hr : r < n)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) :
    mirror ν (gibbsAverage (box r) X) n = mirror ν X n := by
  have hs' : DependsOn X (box (r + 1) : Set Site) :=
    hs.mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.le_succ _)))
  have hq : DependsOn (gibbsAverage (box r) X) (box (r + 1) : Set Site) := by
    have hu := wall_dependsOn (Nat.succ_pos r) hX.1 hs'
    exact hu.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  rw [mirror, mirror, flip_resample_left hν hr hX (hX.gibbsAverage _) hq,
    flip_swap hν _ _ hX (hX.gibbsAverage _), flip_resample_left hν hr hX hX hs']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
