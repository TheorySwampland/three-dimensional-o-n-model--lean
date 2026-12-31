module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier
public import Mathlib.Analysis.Analytic.Basic

/-! The Taylor data issued to the layer of the first chart. The order is measured in the joint variables of the real arc and the local sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

/-- A homogeneous input with prescribed first response on the source axis. -/
structure Shell {κ : Type} (F : Frame κ) (u r : ℝ) (X : Finset Site)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →L[ℝ] Support.Space F u r X) (K : ℝ) where
  series : FormalMultilinearSeries ℝ (ℝ × V) (Support.Space F u r X)
  order : ∀ n < X.card, series n = 0
  zero : series 0 = 0
  first : ∀ v, series 1 (fun _ => (0,v)) = J v
  bound : ∀ n, ‖series n‖ ≤ K^n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
