module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Iterate

/-! A forward difference spends one power of the height in a
reflected square root. The remaining two powers increase with the
radius, uniformly in all directions of the differences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Construction.Displacement
open Thermal.Dose.Transport (magnet magnet_pos)
open Common (spin spin_local)
open Shell (mirror)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem bounded (d : Fin 2) (I : List (Fin 3)) :
    IsBoundedObservable (differences I (spin d)) := by
  induction I with
  | nil => exact coordinate_bounded 0 d
  | cons i I ih => exact Shell.Slide.bounded_delta ih (Construction.Displacement.step i)

theorem support (hν : IsFreeBoundaryState betaChi ν) (d : Fin 2)
    {r : ℕ} {I : List (Fin 3)} (hr : I.length ≤ r) :
    DependsOn (differences I (spin d)) (box r : Set Site) := by
  have hx := inBox_bounded ν (coordinate_bounded 0 d) (spin_local d 0)
  exact ((hx.differences hν I).enlarge (by omega : 0 + I.length ≤ r)).dependsOn

theorem reflected (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {n : ℕ} (hn : 0 < n) :
    ∃ D > (0:ℝ), ∀ h : ℕ, 64 ≤ h → 2*n ≤ h →
      ∀ (d : Fin 2) (I : List (Fin 3)), I.length = n →
        (h:ℝ)^(n+2) * mirror ν (differences I (spin d)) h ≤
          D * ((h:ℝ)^2 * magnet ν h) := by
  obtain ⟨A,hA,ha⟩ := spin_mirror hν ht
  have hk := stepCost_pos
  refine ⟨(4 * stepCost * n)^n * A, by positivity, ?_⟩
  intro h hh hnh d I hI
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx := inBox_bounded ν (coordinate_bounded 0 d) (spin_local d 0)
  have hu := differences_half hν hx I (by omega : 0 ≤ h/2) (by omega)
  rw [hI] at hu
  refine (mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_left (ha h hh d) (by positivity))) (by positivity)).trans_eq ?_
  rw [pow_add, div_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
