module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Arms
import Mathlib.Tactic.Ring

/-! Keep the two real folding weights outside the diagonal coefficient.
This formula holds for a common signed path of arbitrary finite degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)

theorem arm (u : Wide) (θ : X → ℤ → Table.Map F.Tone) (l : ℕ)
    (h : ∀ a c, AnalyticAt ℝ (timed B u l a c ∘ θ) 0)
    (a c : ι) (i : ℕ) (x : X) :
    jetValue (Lag.Clock.arm B u l a c ∘ θ) i x =
      ∑ q : κ × κ, jetValue (timed B u l q.1 q.2 ∘ θ) i x *
        (B.fold (a,q.1) * B.spread (q.2,c)) := by
  let f := fun q : κ × κ => timed B u l q.1 q.2 ∘ θ
  let w := fun q : κ × κ => B.fold (a,q.1) * B.spread (q.2,c)
  have he : Lag.Clock.arm B u l a c ∘ θ = fun z => ∑ q, w q * f q z :=
    funext fun z => sum_congr rfl fun q _ => mul_comm _ _
  rw [he,← coeff_jet,jet_sum (F := fun q z => w q * f q z)
    (fun q => analyticAt_const.mul (h q.1 q.2)),map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [jet_scale _ (h q.1 q.2),map_smul,coeff_jet,smul_eq_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
