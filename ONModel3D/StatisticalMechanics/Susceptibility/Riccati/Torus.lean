module

public import ONModel3D.StatisticalMechanics.Susceptibility.Riccati.Frame
public import ONModel3D.StatisticalMechanics.Susceptibility.Mass.Bound

/-! The same-sign defect matrix on a periodic box is translation-invariant.
The comparison of a single square-root sum thus applies to the periodic row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati

open PhaseDiagram.Threshold (Side Cube project)
open Stiffness.Slab (torusKernel kernel kernel_shift act_eq profile)
open ExternalField.Decay (graphAction)
open Torus (homogeneous frame homogeneous_T homogeneous_m)

variable {N : ℕ+} {i j k : Fin N} {β h : ℝ} {L : Side}
  (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hβ : 0 < β)

/-- The longitudinal uncentered product also depends only on the separation.
The kernel shift lemma does not need distinct axes. -/
theorem longitudinal (t : ℝ) (x y : Cube L) :
    LeeYang.mean ((frame (homogeneous i j k hij hik hjk hβ) L).action (fun _ => t))
      (fun σ => (σ x).val i * (σ y).val i) = torusKernel i i β t (project L) (y-x) := by
  rw [← kernel_shift, kernel, act_eq]
  change LeeYang.mean (graphAction Prod.fst (FixedCenter.Large.target (project L)) (fun _ => β)
    (0 + profile i (fun _ => t)) 0) _ = _
  rw [zero_add]

theorem matrix_shift (x y : Cube L) (t : ℝ) :
    matrix (frame (homogeneous i j k hij hik hjk hβ) L) x y t =
      matrix (frame (homogeneous i j k hij hik hjk hβ) L) 0 (y - x) t := by
  have hi : (frame (homogeneous i j k hij hik hjk hβ) L).i = i := rfl
  simp only [hi, matrix, Frame.defect, homogeneous_T, homogeneous_m, longitudinal,
    sub_zero]

theorem roots_equal (x y : Cube L) (t : ℝ) :
    roots (matrix (frame (homogeneous i j k hij hik hjk hβ) L)) x t =
      roots (matrix (frame (homogeneous i j k hij hik hjk hβ) L)) y t := by
  let H := matrix (frame (homogeneous i j k hij hik hjk hβ) L)
  have he (z : Cube L) : roots H z t = roots H 0 t := by
    rw [roots]
    exact (Finset.sum_congr rfl fun u _ => congrArg Real.sqrt
      (matrix_shift hij hik hjk hβ z u t)).trans
      (Torus.sum_translate z (fun u => Real.sqrt (H 0 u t)))
  exact (he x).trans (he y).symm

include hik hjk hij hβ in
theorem torus_bound (hh : 0 < h)
    (hs : h * ∑ y, Real.sqrt (torusKernel i j β h (project L) y) < 1 / 4) :
    Mass.periodic i j β L 0 ≤ 1 / h + (h ^ 2)⁻¹ := by
  let A := frame (homogeneous i j k hij hik hjk hβ) L
  have he := Mass.periodic_row (L := L) hij hik hjk hβ 0
  rw [← he]
  refine frame_bound A (roots_equal hij hik hjk hβ) 0 hh ?_
  simpa only [A, homogeneous_T, sub_zero] using hs

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati
end
