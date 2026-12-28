module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Probe

/-! The exact signed circulation as a translated magnetic probe.
One linear functional applies to both the main and reference words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate
open Difference (delta)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ} {C : ℝ} {U : Discrete.Raw}
    (B : Finset Site) (W : Fin n → Site → ℝ) (l : Fin n → Fin 2)

def column (ν : ProbabilityMeasure (SpinConfiguration 2)) (i j : Fin 3) (y : Site) : Probe :=
  (variation B W l ν i j y, fun k d =>
    if d = j then
      ⟨move (-y) (strain B W l i k),
        continuous_move (continuous_difference
          (continuous_difference (continuous_packet B W l) k) i) _⟩
    else 0)

def signed (ν : ProbabilityMeasure (SpinConfiguration 2)) (i j : Fin 3) (y : Site) : Probe :=
  column B W l ν i j y - column B W l ν j i y

theorem evaluate_column (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C) (i j : Fin 3) (y : Site) :
    Probe.evaluate hU (column B W l ν i j y) =
      variation B W l ν i j y + delta i (Difference.flux (tensor B W l ν U) j) y := by
  rw [Probe.evaluate_eq, tensor_delta B W l hν hU]
  refine congrArg (variation B W l ν i j y + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [Finset.sum_eq_single j]
  · have he := shift_read hν (hU.measurable k j) (continuous_difference
      (continuous_difference (continuous_packet B W l) k) i) 0 y
    rw [zero_add] at he
    simp only [read, QFTInfra.LatticeMaximalCorrelation.shift_zero] at he
    simp only [column, ite_true]
    exact he.symm
  · exact fun d _ hd => by simp [column, hd]
  · simp

theorem evaluate_signed (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C) (i j : Fin 3) (y : Site) :
    Probe.evaluate hU (signed B W l ν i j y) = curl B W l ν U i j y := by
  rw [signed, map_sub, evaluate_column B W l hν hU, evaluate_column B W l hν hU,
    add_sub_add_comm, ← contact_curl]
  simp only [curl, field, delta]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
