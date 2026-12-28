module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! A mirror at height `s` separates the two boxes used for the free
prediction. Each box contributes the same factor by lattice symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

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

theorem mirror_le_prediction_bounded (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hC : 0 < C)
    (hw : WallGate.Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hX : IsBoundedObservable X) (hS : DependsOn X (box r : Set Site)) (hs : 8 * r < s) :
    mirror ν X s ≤ C * prediction X r := by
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
  have h := (WallGate.wall_bound hν hC hr hw hx).estimate hν hr hx hF hd
  have he (σ : SpinConfiguration 2) :
      boxWord x F σ = X σ * X (σ ∘ axisReflection 2 (2 * s)) := by
    rw [boxWord, Fin.prod_univ_two]
    change X (moveSpin 0 σ) * X (moveSpin (((2 : ℤ) * s) • n.v) σ ∘ n.mirror 0) = _
    rw [show moveSpin 0 σ = σ by funext u; simp [moveSpin], shifted_reflection]
    rw [← Normal.axis_mirror]
  have hh : ∏ i, prediction (F i) r = prediction X r ^ 2 := by
    rw [Fin.prod_univ_two]
    change prediction X r * prediction (fun σ => X (σ ∘ n.mirror 0)) r = _
    rw [prediction_mirror, sq]
  simp only [he, hh, ← mul_pow] at h
  exact Real.sqrt_le_iff.mpr
    ⟨mul_nonneg hC.le (prediction_nonneg X r), (le_abs_self _).trans h⟩

/-- Each wall costs one `C` on the reflection square. After taking the
square root a single factor `C` suffices, also for unbounded readings. -/
theorem mirror_le_prediction (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hC : 0 < C)
    (hw : WallGate.Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hX : Measurable X) (hx : MemLp X 2 ν.toMeasure)
    (hS : DependsOn X (box r : Set Site)) (hs : 8 * r < s) :
    mirror ν X s ≤ C * prediction X r := by
  have hi := hx.integrable (by norm_num)
  refine le_of_tendsto_of_tendsto (tendsto_mirror_cut hν hX hx s)
    ((tendsto_prediction_cut hν hX hi hS hr le_rfl).const_mul C) ?_
  exact .of_forall fun j => mirror_le_prediction_bounded hν hr hC hw
    (orbitCut_bounded hX j) (orbitCut_dependsOn hS j) hs

theorem mirror_bound_of_twist (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ X, Measurable X → MemLp X 2 ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8 * r < s → mirror ν X s ≤ C * prediction X r := by
  obtain ⟨C, hC, hw⟩ := WallGate.heatedPinning ht
  refine ⟨C, hC, ?_⟩
  intro r hr X hX hx hS s hs
  exact mirror_le_prediction hν hr hC (hw betaChi Threshold.betaChi_pos.le le_rfl r hr).1
    hX hx hS hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
