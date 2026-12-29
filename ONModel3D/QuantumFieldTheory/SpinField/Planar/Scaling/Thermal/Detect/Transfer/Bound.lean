module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! The mirror norm is bounded by the prediction on a smaller wall, with one
constant for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Shell
open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {r s : ℕ} {C : ℝ}

private theorem apart_reflection (n : Normal) (h : 8 * r < s) :
    Apart ![0, ((2 : ℤ) * s) • n.v] r := by
  have hd : 16 * (r : ℝ) < dist (((2 : ℤ) * s) • n.v) 0 := by
    rw [n.dist_zsmul_v, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      abs_of_nonneg (by positivity)]
    have hh : 8 * (r : ℝ) < s := by exact_mod_cast h
    linarith only [hh]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rw [dist_comm]
    exact hd
  · exact hd
  · exact (hij rfl).elim

private theorem shifted_reflection (n : Normal) (s : ℕ) (σ : SpinConfiguration 2) :
    moveSpin (((2 : ℤ) * s) • n.v) σ ∘ n.mirror 0 = σ ∘ n.mirror (2 * s) := by
  funext u
  rw [Function.comp_apply, moveSpin, Function.comp_apply, n.mirror_zero, n.mirror_eq]

theorem mirror_le_prediction_bounded (hν : Row β ν)
    (hr : 0 < r) (hC : 0 < C)
    (hw : WallGate.Cost β (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hX : IsBoundedObservable X) (hS : DependsOn X (box r : Set Site)) (hs : 8 * r < s) :
    mirror ν X s ≤ C * prediction β X r := by
  let n := Normal.axis 2
  let x : Fin 2 → Site := ![0, ((2 : ℤ) * s) • n.v]
  let F : Fin 2 → Observable := ![X, fun σ => X (σ ∘ n.mirror 0)]
  have hx : Apart x r := apart_reflection n hs
  have hF (i : Fin 2) : IsBoundedObservable (F i) := by
    fin_cases i
    · exact hX
    exact hX.reindex _
  have hd (i : Fin 2) : DependsOn (F i) (box r : Set Site) := by
    fin_cases i
    · exact hS
    intro σ τ he
    refine hS fun u hu => he (n.mirror 0 u) ?_
    have h := (n.mirror_isometry 0).dist_eq u 0
    rw [show n.mirror 0 0 = 0 by simp, dist_zero_right, dist_zero_right] at h
    exact mem_box_norm.mpr (h.trans_le (mem_box_norm.mp hu))
  have h := (Detect.wall_bound hν hC hr hw hx).estimate hν hr hx hF hd
  have he (σ : SpinConfiguration 2) :
      boxWord x F σ = X σ * X (σ ∘ axisReflection 2 (2 * s)) := by
    rw [boxWord, Fin.prod_univ_two]
    change X (moveSpin 0 σ) * X (moveSpin (((2 : ℤ) * s) • n.v) σ ∘ n.mirror 0) = _
    rw [show moveSpin 0 σ = σ by funext u; simp [moveSpin], shifted_reflection]
    rw [← Normal.axis_mirror]
  have hh : ∏ i, prediction β (F i) r = prediction β X r ^ 2 := by
    rw [Fin.prod_univ_two]
    change prediction β X r * prediction β (fun σ => X (σ ∘ n.mirror 0)) r = _
    rw [prediction_mirror hX.1, sq]
  simp only [he, hh, ← mul_pow] at h
  exact Real.sqrt_le_iff.mpr
    ⟨mul_nonneg hC.le (prediction_nonneg X r), (le_abs_self _).trans h⟩

theorem mirror_bound_of_twist (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ r : ℕ, 0 < r → ∀ X, IsBoundedObservable X →
      DependsOn X (box r : Set Site) → ∀ s : ℕ,
          8 * r < s → mirror ν X s ≤ C * prediction β X r := by
  obtain ⟨C, hC, hw⟩ := WallGate.heatedPinning ht
  refine ⟨C, hC, ?_⟩
  intro β ν hν r hr X hX hS s hs
  exact mirror_le_prediction_bounded hν hr hC (hw β hν.pos.le hν.le r hr).1
    hX hS hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
