module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift

/-! Lattice reflections in coordinate and diagonal planes. They preserve every
reflection positive law, are positive on the closed half-space, and map coordinate
directions to signed coordinate directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (Normal)
open QuantumFieldTheory.SpinField.Critical (RealTest HasCubicSymmetry)
open QFTInfra.LatticeMaximalCorrelation
  (IsReflectionPositiveState ReflectionPositive axisReflection diagonalReflection)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (reflectSite negativeDiagonalSite negativeDiagonalSite_apply latticePoint)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem site_axis (i : Fin 3) : ⇑(Normal.axis i).mirror.site = axisReflection i 0 := by
  change ⇑(reflectSite i) = axisReflection i 0
  funext x
  simp [axisReflection, reflectSite]

theorem site_diagonal (i j : Fin 3) (hij : i ≠ j) :
    ⇑(Normal.diagonal i j hij).mirror.site = diagonalReflection i j 1 0 := by
  change ⇑(negativeDiagonalSite i j) = diagonalReflection i j 1 0
  funext x k
  simp [negativeDiagonalSite_apply i j hij, diagonalReflection]

theorem mirror_preserving (hr : IsReflectionPositiveState ν.toMeasure) (w : Normal) :
    MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ w.mirror.site)
      ν.toMeasure ν.toMeasure := by
  cases w with
  | axis i =>
    rw [site_axis]
    exact HasCubicSymmetry.axis hr.cubic hr.stationary i 0
  | diagonal i j hij =>
    rw [site_diagonal]
    exact HasCubicSymmetry.diagonal hr.cubic hr.stationary i j hij 1 (.inl rfl) 0

/-- Positivity holds on the closed half-space, which contains the fixed sites. -/
theorem mirror_positive (hr : IsReflectionPositiveState ν.toMeasure) (w : Normal) :
    ReflectionPositive ν.toMeasure {x | 0 ≤ w.mirror.height x} w.mirror.site := by
  cases w with
  | axis i =>
    rw [site_axis]
    intro A hA hsub
    refine hr.axis i 0 A hA fun x hx => ?_
    have hh : 0 ≤ x i := hsub hx
    change 0 ≤ 2 * x i
    omega
  | diagonal i j hij =>
    rw [site_diagonal]
    intro A hA hsub
    refine hr.diagonal i j hij 1 (.inl rfl) 0 A hA fun x hx => ?_
    have hh : 0 ≤ x i + x j := hsub hx
    change 0 ≤ x i + 1 * x j
    omega

private theorem exists_site_step (w : Normal) (i : Fin 3) : ∃ (k : Fin 3) (s : ℤ),
    (s = 1 ∨ s = -1) ∧
      ∀ x, w.mirror.site (x + Pi.single i 1) = w.mirror.site x + Pi.single k s := by
  cases w with
  | axis a =>
    simp only [site_axis]
    by_cases h : i = a
    · subst h
      refine ⟨i, -1, .inr rfl, fun x => funext fun j => ?_⟩
      by_cases hj : j = i <;> simp [axisReflection, hj]
      omega
    · refine ⟨i, 1, .inl rfl, fun x => funext fun j => ?_⟩
      by_cases hj : j = a
      · subst hj
        simp [axisReflection, Ne.symm h]
      · simp [axisReflection, hj]
  | diagonal a b hab =>
    simp only [site_diagonal]
    by_cases ha : i = a
    · subst ha
      refine ⟨b, -1, .inr rfl, fun x => funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp [diagonalReflection, hab, hab.symm]
      by_cases hj' : j = b
      · subst hj'
        simp [diagonalReflection, hj]
        omega
      · simp [diagonalReflection, hj, hj']
    by_cases hb : i = b
    · subst hb
      refine ⟨a, -1, .inr rfl, fun x => funext fun j => ?_⟩
      by_cases hj : j = a
      · subst hj
        simp [diagonalReflection]
        omega
      by_cases hj' : j = i
      · subst hj'
        simp [diagonalReflection, hj]
      · simp [diagonalReflection, hj, hj']
    · refine ⟨i, 1, .inl rfl, fun x => funext fun j => ?_⟩
      by_cases hj : j = a
      · subst hj
        simp [diagonalReflection, Ne.symm ha, Ne.symm hb]
      by_cases hj' : j = b
      · subst hj'
        simp [diagonalReflection, hj, Ne.symm ha, Ne.symm hb]
      · simp [diagonalReflection, hj, hj']

/-- A reflection maps each coordinate direction to a signed coordinate direction. -/
theorem exists_step (w : Normal) (i : Fin 3) : ∃ (k : Fin 3) (s : ℤ), (s = 1 ∨ s = -1) ∧
    (∀ x, w.mirror.site (x + Pi.single i 1) = w.mirror.site x + Pi.single k s) ∧
      w.mirror.reflect (Pi.single i 1) = Pi.single k (s:ℝ) := by
  obtain ⟨k,s,hs,h⟩ := exists_site_step w i
  refine ⟨k,s,hs,h,?_⟩
  have hl (z : Fin 3) (t : ℤ) : latticePoint 1 (Pi.single z t) = Pi.single z (t:ℝ) := by
    funext j
    by_cases hj : j = z
    · subst hj
      simp [latticePoint]
    · simp [latticePoint, Pi.single_eq_of_ne hj]
  have h0 : latticePoint 1 0 = 0 := by
    funext j
    simp [latticePoint]
  have hz : w.mirror.site 0 = 0 := by
    have h1 := w.mirror.reflect_grid 1 0
    rw [h0, map_zero] at h1
    funext j
    have h2 := congrFun h1 j
    simpa [latticePoint] using h2.symm
  have h1 := w.mirror.reflect_grid 1 (Pi.single i 1)
  have h2 := h 0
  rw [zero_add, hz, zero_add] at h2
  rw [h2, hl, hl, Int.cast_one] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
