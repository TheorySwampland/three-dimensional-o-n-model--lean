module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Canonical
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-!
# Pointwise calibration on continuous wall densities

A single matrix is used at each width. Its entries realize every
admissible coefficient and obey the measured density bound without
changing the constant on an exceptional set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open Construction (freeCube HasDualBound)
open SignedWindow

variable {n : ℕ} {c : Part} {X : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration}

/-- Pick the unit matrix entry for each reference polarization. -/
def wallRead : Part → Tensor → ℝ
  | .diagonal, T => T 0 0
  | .shear, T => 2 * T 0 1

theorem wallRead_unit (c : Part) (a : ℝ) : wallRead c (a • polarization c) = a := by
  cases c <;> norm_num [wallRead, polarization]
  ring

namespace Calibrated

theorem canonical_wall (h : Calibrated ν Δ B z D) (hν : IsFreeBoundaryState betaChi ν)
    (hb : HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) (hn : 0 < n) :
    IsWallDensity c (dualTensor D c) n (wall (signedResponse D c) n) := by
  have hd := (h.isCylinderDual hν c).wall_density
    (h.signedResponse_density_bound hb (zero_lt_one : (0:ℝ) < 1)) hn
  refine ⟨hd.scalar, hd.support, hd.symmetric, hd.component, ?_⟩
  intro X hX hx
  rw [← signedResponse_of_scalar D c hX]
  exact hd.represents _ hX hx

theorem continuous_canonical_wall (h : Calibrated ν Δ B z D) (hν : IsFreeBoundaryState betaChi ν)
    (hb : HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) (n : ℕ) :
    Continuous (wall (signedResponse D c) n) :=
  (h.isCylinderDual hν c).continuous_wall
    (h.signedResponse_density_bound hb (zero_lt_one : (0:ℝ) < 1)) n

theorem canonical_wall_bound (h : Calibrated ν Δ B z D) (hν : IsFreeBoundaryState betaChi ν)
    (hb : HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ σ i j,
      |wall (signedResponse D c) n σ i j| ≤ C * (n : ℝ) ^ 3 / D.factor c n := by
  obtain ⟨C, hC, hc⟩ := h.exists_wall_density hν hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 0] with n hh hn σ i j
  obtain ⟨d, hd, hbound⟩ := hh
  have hw := h.canonical_wall hν hb hn
  refine freeCube_local_le ((h.continuous_canonical_wall hν hb n).matrix_elem i j).abs
    continuous_const (fun _ _ e => congrArg abs (hw.dependsOn_entry i j e))
    (fun _ _ _ => rfl) ?_ σ
  filter_upwards [hw.unique hd] with τ he
  rw [he]
  exact hbound τ i j

theorem coefficient_eq_wall (h : Calibrated ν Δ B z D) (hν : IsFreeBoundaryState betaChi ν)
    (hb : HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) (hn : 0 < n)
    (hX : Admissible c X) (hx : DependsOn X (box n : Set Site)) :
    D.coefficient c X =
      ∫ σ, wallRead c (wall (signedResponse D c) n σ) * X σ ∂(freeCube n).toMeasure := by
  have he := (h.canonical_wall hν hb hn).represents X hX.scalar hx
  conv_lhs => rw [← wallRead_unit c (D.coefficient c X), ← h.dualTensor_admissible hX]
  cases c with
  | diagonal => exact he 0 0
  | shear =>
    simp only [wallRead, mul_assoc, integral_const_mul]
    exact congrArg (2 * ·) (he 0 1)

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
