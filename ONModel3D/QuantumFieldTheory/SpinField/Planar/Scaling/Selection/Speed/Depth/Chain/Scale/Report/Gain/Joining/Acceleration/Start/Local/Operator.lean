module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Layer

/-! At a fixed width and input graph the signed action is continuous linear
in the full vector of arm coefficients and the scalar vacuum reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Coefficients (Values)
open scoped NNReal

namespace Placement

variable (p : Placement F u r U T b) {M t : ℝ} {s : ℝ≥0}

def signedMap (a : Wide) (w : Fiber F u r X) :
    Values F →L[ℝ] N (Site × Fiber F u r X) :=
  (∑ i, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.ends.count => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ _ ℝ)).smulRight ((p.inward X i a).run w)) +
  (-ContinuousLinearMap.snd ℝ _ ℝ).smulRight ((p.subtract X).row.run w)

theorem signedMap_apply (a : Wide) (w : Fiber F u r X) (v : Values F) :
    p.signedMap a w v = (p.signed X a v.1 v.2).run w := by
  rw [signedMap,_root_.add_apply,_root_.sum_apply]
  change _ = (∑' i, v.1 i • (p.inward X i a).run w) + (-v.2) • (p.subtract X).row.run w
  rw [tsum_fintype]
  rfl

theorem signedMap_pair (a : Wide) (w : Fiber F u r X) (d : Coefficients F M) (j : ℕ) :
    p.signedMap a w (d.pair j) = (p.layer d X a j).run w :=
  p.signedMap_apply a w _

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
