module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Recenter

/-! A moving Taylor center changes the coefficients, leaving the registered
measure at the base unchanged after summation at the reverse displacement. -/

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

variable {d : Coefficients F M} {f : ℝ → Values F}

theorem layer_hasSum (hd : d.Taylor f s t) {x : ℝ} (hx : ‖x‖ < (s : ℝ))
    (a : Wide) (w : Fiber F u r X) :
    HasSum (fun j => x^j • (p.layer d X a j).run w)
      ((p.signed X a (f (t+x)).1 (f (t+x)).2).run w) := by
  have h := (hd.hasSum hx).mapL (p.signedMap a w)
  rw [p.signedMap_apply] at h
  exact h.congr_fun fun j => by rw [map_smul,p.signedMap_pair]

theorem reverse (hd : d.Taylor f s t) (ht : ‖t‖ < (s : ℝ))
    (a : Wide) (w : Fiber F u r X) :
    HasSum (fun j => (-t)^j • (p.layer d X a j).run w)
      ((p.signed X a (f 0).1 (f 0).2).run w) := by
  have h := p.layer_hasSum hd (x := -t) (by rwa [norm_neg]) a w
  rwa [add_neg_cancel] at h

theorem reverse_eval (hd : d.Taylor f s t) (ht : ‖t‖ < (s : ℝ))
    (a : Wide) (w : Fiber F u r X) (g : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun j => (-t)^j * N.eval _ ((p.layer d X a j).run w) g)
      ((∑ i, (f 0).1 i * ∑' n, ∫ y in region r X,
        restrictDensity F i T b a n (w.val,y) * g (output i T b n w y)) -
      (f 0).2 * ∫ y in region r X, subtraction F T b (w.val,y) * g (site r y,w)) := by
  rw [← p.signed_eval]
  let L := (ContinuousLinearMap.apply ℝ ℝ g).comp (N.eval (Site × Fiber F u r X))
  exact ((p.reverse hd ht a w).mapL L).congr_fun fun j => by rw [map_smul]; rfl

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
