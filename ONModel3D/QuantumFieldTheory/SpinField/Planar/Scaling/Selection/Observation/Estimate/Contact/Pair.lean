module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Summation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairKernel

/-! In the reference pair the two position factors combine to the
relative displacement. Coincident sites give exactly zero velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory
open Stress.Fixed.Construction.Displacement renaming step → axis

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (d : Site) : ℝ := twoPoint ν d / 2

def derivative (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 3) (d : Site) : ℝ :=
  (d i : ℝ) / 2 * (pair ν (d + axis i) - pair ν (d - axis i))

theorem moment_pair (hν : IsFreeBoundaryState betaChi ν) (x : Fin 2 → Site) :
    spinMoment ν (fun _ => (0 : Fin 2)) x = pair ν (x 1 - x 0) := by
  have h := Mesh.input_of_free hν
  change spinMoment ν (fun _ => 0) x = _
  rw [spinMoment, pair, Threshold.twoPoint_eq]
  simp only [Fin.prod_univ_two, h.symmetric.coordinate_pair h.reflected.stationary]
  rfl

theorem pair_nonneg (hν : IsFreeBoundaryState betaChi ν) (d : Site) : 0 ≤ pair ν d :=
  div_nonneg (Threshold.twoPoint_nonneg hν d) zero_le_two

theorem pair_le (hν : IsFreeBoundaryState betaChi ν) (d : Site) : pair ν d ≤ twoPoint ν d :=
  div_le_self (Threshold.twoPoint_nonneg hν d) one_le_two

private theorem step_neg (i : Fin 3) : Pi.single i (-1 : ℤ) = -axis i := by
  funext k
  by_cases hk : k = i
  · subst k
    simp
  · simp [Pi.single_eq_of_ne hk, Stress.Fixed.Construction.Displacement.step]

theorem velocity_pair (hν : IsFreeBoundaryState betaChi ν) (x : Fin 2 → Site) :
    velocity ν (fun _ => 0) x = ∑ i, derivative ν i (x 1 - x 0) := by
  rw [velocity, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [derivative, displacement, moment_pair hν, step, Pi.add_apply,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.single_eq_of_ne (by decide :
      (0 : Fin 2) ≠ 1), Pi.single_eq_same, add_zero, step_neg, Pi.sub_apply, Int.cast_sub]
  rw [show (Pi.single i (1 : ℤ) : Site) = axis i from rfl,
    show x 1 - (x 0 + axis i) = x 1 - x 0 - axis i by abel,
    show x 1 - (x 0 + -axis i) = x 1 - x 0 + axis i by abel,
    show x 1 + axis i - x 0 = x 1 - x 0 + axis i by abel,
    show x 1 + -axis i - x 0 = x 1 - x 0 - axis i by abel]
  ring

theorem velocity_diagonal (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    velocity ν (fun _ => 0) (fun _ : Fin 2 => x) = 0 := by
  simp [velocity_pair hν, derivative]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
end
