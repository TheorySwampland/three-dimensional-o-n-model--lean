module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column.Coefficient

/-! Contract the ordinary, unrepriced physical motor with the tested lifted directions and the actual dual matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel

open Finset Network Network.Flow Acceleration
open Start.Transfer.RealArc (atoms dual)
open Start.Local (amplitude amplitude_apply)
open scoped Classical

variable {κ ι : Type} {F : Frame κ}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {o : F.Tables} {T : Tuning κ}
    {P : Flow.Family → ℝ}
    (s : F.Solvable ι T r o P) (W : Flow.Family → ℝ)

theorem clamped_eq {D : Slot.Block κ}
    (hD : ∀ j k, s.twin.form W (j,k) = D (Pi.single k 1) j) :
    (dual s).form W = matrix F D := by
  funext i
  change (∑ k, (∑ j, s.twin.form W (j,k) * F.ends.right j i.2) * F.ends.left k i.1) = _
  simp only [matrix,hD]

theorem atoms_uniform
    (ha : ∀ j : Fin r, ∃ b : κ → ℝ, Experiment.Price.Fixed F b ∧
      ∀ k, (atoms s).form W (k,j) = ∑ i, b i * F.ends.right i k)
    (v : Fin r → ℝ) : Turn.Column.uniform F (Start.Physical.column (atoms s) W v) := by
  intro g V
  simp only [Start.Physical.column,sum_mul,mul_assoc]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin F.ends.count)))
    (t := (univ : Finset (Fin r)))]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨b,hb,he⟩ := ha j
  have hv (k) : (atoms s).form W (k,j) = amplitude F b k :=
    (he k).trans (amplitude_apply F b k).symm
  simp only [hv,← mul_sum]
  exact congrArg (v j * ·) (Turn.Column.read_fixed hb g V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel
end
