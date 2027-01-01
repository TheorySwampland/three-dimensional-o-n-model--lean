module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Resum

/-! The discount is a fixed contraction on the output of each row,
including when the Taylor center moves. The scalar subtraction is
unchanged. -/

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

variable {c M t : ℝ} (hc : 1 ≤ c) (p : Placement F u r U T b)
    {d : Coefficients F M} {f : ℝ → Values F} {s : ℝ≥0}

theorem reduced_signed (a : Wide) (v : Fin F.ends.count → ℝ) (q : ℝ)
    (w : Fiber F u r X) (g : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (((p.signed X a v q).discount hc).run w) g =
      (∑ i, v i * ∑' n, (c⁻¹)^n * ∫ y in region r X,
        restrictDensity F i T b a n (w.val,y) * g (output i T b n w y)) -
      q * ∫ y in region r X, subtraction F T b (w.val,y) * g (site r y,w) := by
  rw [Row.discount_eval,p.signed_eval]
  simp only [p.reduced_integral hc w g,reduced_scalar hc w g]

include hc in
theorem reduced_reverse (hd : d.Taylor f s t) (ht : ‖t‖ < (s : ℝ))
    (a : Wide) (w : Fiber F u r X) :
    HasSum (fun j => (-t)^j • ((p.layer d X a j).discount hc).run w)
      (((p.signed X a (f 0).1 (f 0).2).discount hc).run w) := by
  have h := (p.reverse hd ht a w).mapL (Row.reduce hc (Row.depth w))
  exact h.congr_fun fun j => by rw [map_smul]; rfl

theorem reduced_reverse_eval (hd : d.Taylor f s t) (ht : ‖t‖ < (s : ℝ))
    (a : Wide) (w : Fiber F u r X) (g : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun j => (-t)^j * N.eval _ (((p.layer d X a j).discount hc).run w) g)
      ((∑ i, (f 0).1 i * ∑' n, (c⁻¹)^n * ∫ y in region r X,
        restrictDensity F i T b a n (w.val,y) * g (output i T b n w y)) -
      (f 0).2 * ∫ y in region r X, subtraction F T b (w.val,y) * g (site r y,w)) := by
  rw [← p.reduced_signed hc]
  let L := (ContinuousLinearMap.apply ℝ ℝ g).comp (N.eval (Site × Fiber F u r X))
  exact ((p.reduced_reverse hc hd ht a w).mapL L).congr_fun fun j => by rw [map_smul]; rfl

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
