module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Solve

/-! The two signed point responses use the same upper block and the same normalization as the actual motor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Filter Finset Network Network.Flow
open Slot (Block)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {r : ℕ} (s : F.Solvable ι N r o V)
    (W : Flow.Family → ℝ)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def source (c : Fin 2) (j : Fin r) (i : κ) :=
  (F.source N s.density rfl s.motor.zeroth rfl).form W (i,c,j)

def field : Block (κ ⊕ Fin 2) :=
  arrange ((F.propagator s.ladder rfl s.climb rfl).form W)
    ((F.fixed N s.motor.zeroth rfl).form W) N.normal

theorem response (a : κ ⊕ Fin 2) (c : Fin 2) (j : Fin r) :
    s.motor.near.form W (a,c,j) = solve ((field s W)⁻¹ʳ) (source s W c j) a := by
  let K := Symbol.bordered (F.propagator s.ladder rfl s.climb rfl)
    (F.fixed N (F.geometric s.climb rfl) rfl) rfl rfl s.steady N.normal s.point
  change (∑ i, K.form W (a,.inl i) * source s W c j i) = _
  rw [solve_apply]
  refine sum_congr rfl fun i _ => congrArg (· * source s W c j i) ?_
  exact read_inverse _ _ rfl rfl s.steady N.normal s.point W a (.inl i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
