module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Origin

/-! Express the generated inner reading as a convolution of the physical outer reading with the exact relative evolution. This identity does not discard insertions that cross the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset Network Network.Flow
open Acceleration.Start (damp)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {B : ℝ} {η θ : Wide} {X : Finset Site} (D : Record F W η θ B X)
variable {V : Type} [MeasurableSpace V] {C : ℝ} {Y : Finset Site}
    (L : Record F V η θ C Y)
    (φ : W → V) (hφ : Measurable φ) (hG : ∀ w, L.graph (φ w) = D.graph w)

variable (hD : D.Natural) (hL : L.Natural)
open Precision.Shuffle (splitAt)

def correction := change (step D hD) (step L hL) (origin D L φ hφ hG)

theorem fold (f : Table.Map V) (m : ℕ) :
    coefficients D hD (N.pre φ hφ f) m =
      splitAt m (fun i j => correction D L φ hφ hG hD hL i (coefficients L hL f j)) := by
  refine unique (step D hD) (generated D hD _) (transport_step _ _ (origin D L φ hφ hG)
    (generated L hL f)) ?_ m
  rw [transport_zero,origin_initial]

theorem fold_at (f : Table.Map V) (m : ℕ) (a : Band η θ) (w : W) :
    D.evolution (D.seed (N.pre φ hφ f)) a m w =
      ∑ i ∈ range (m+1), valueAt D a
        (correction D L φ hφ hG hD hL i (coefficients L hL f (m-i))) w := by
  rw [← coefficients_at D hD,fold D L φ hφ hG hD hL f]
  change Table.eval w (valueAt D a (splitAt m (fun i j =>
    correction D L φ hφ hG hD hL i (coefficients L hL f j)))) = _
  rw [splitAt,map_sum,map_sum]
  rfl

theorem first (f : space L) (a : Band η θ) (w : W) :
    valueAt D a (correction D L φ hφ hG hD hL 1 f) w =
      N.eval W (D.run a 0 w) (N.pre φ hφ (valueAt L a f)) -
        N.eval V (L.run a 0 (φ w)) (valueAt L a f) := by
  rw [correction,change_one,map_sub]
  change Table.eval w (valueAt D a (step D hD 0 (origin D L φ hφ hG f)) -
    valueAt D a (origin D L φ hφ hG (step L hL 0 f))) = _
  rw [map_sub,Table.eval_apply,Table.eval_apply,step_at,origin_pre,origin_at,step_at]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end
