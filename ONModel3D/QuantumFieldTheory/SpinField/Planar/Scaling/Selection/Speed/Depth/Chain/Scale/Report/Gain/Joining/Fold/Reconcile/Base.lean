module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Rung
import Mathlib.Tactic.Ring

/-! Read one bridge with its own right dual at the moving base before projection to the low eigenspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile

open Filter Finset Network Meet PowerSeries WordJet
open Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Wide)

def openArm (Y : Flow.Family → ℝ) (j : ℕ) (a c : κ) :=
  (F.ratio.val^3)^(j+1) * ∑ i, bridgeMatrix F Y (j+1) a i * B.twin.form Y (i,c)

def atBase (j : ℕ) (a c : κ) (x : Table.Map F.Tone) :=
  openArm B (Flow.value F.cost F.period_pos (F.put o u.width x) u.width) j a c

theorem armAt_eq (j : ℕ) (a c : ι) (x : Table.Map F.Tone) :
    armAt B u j a c x = ∑ p : κ × κ,
      atBase B u j p.1 p.2 x * (B.fold (a,p.1) * B.spread (p.2,c)) := by
  rw [armAt,armForm,mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile
end
