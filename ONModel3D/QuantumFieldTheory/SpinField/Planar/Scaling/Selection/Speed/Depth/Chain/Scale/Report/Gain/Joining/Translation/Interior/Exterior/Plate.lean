module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Arm
import Mathlib.Tactic.Positivity

/-! Apply the outward chain budgets to the actual crown and to the scaled extra source cell. The enclosing width can be chosen independently of the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow Network.Flow.Room
open Network.Volume (unitVolume)
open Acceleration.Support (Carrier Fiber omega_cover)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {q : Flow.Sphere} {w : Flow.Family}
    {r u : ℝ} {X : Finset Site} {η a : Wide}

set_option maxHeartbeats 950000

def outerFee (F G : Frame κ) (η : Wide) (L ε : ℝ) (k : ℕ) :=
  (max 1 G.cost)^(1+k) * exp (η.val * Line.outerCost F.ratio.val k L ε)

def sourceFee (F G : Frame κ) (η : Wide) (L : ℝ) :=
  max 1 G.cost * exp (η.val * Line.outerCost F.ratio.val 1 L 1)

theorem outerFee_pos (F G : Frame κ) (η : Wide) (L ε : ℝ) (k : ℕ) :
    0 < outerFee F G η L ε k := by unfold outerFee; positivity

theorem sourceFee_pos (F G : Frame κ) (η : Wide) (L : ℝ) :
    0 < sourceFee F G η L := by unfold sourceFee; positivity

variable (hr : G.ratio.val = F.ratio.val) (hη : η.val ≤ 1/2)
    (w : Flow.Family) (q : Flow.Sphere) (n : ℕ)

include hr hη

theorem outer_price (hf : Fit F) (k : Fin F.ends.count) :
    load G.ratio.val G.cost η.val (Flow.join w (F.crown k ((w,q),n))) ≤
      paddedPrice G η w q * outerFee F G η 4 F.ends.unit.val (F.ends.outer k).size *
        layerRate F.ratio.val^n := by
  rw [load_price,hr]
  exact layer_price hr hη (by positivity) (crown_price hr w q n k)
    ((fits_outer hf k).crown hf le_rfl w q n).size

theorem source_price {L : ℝ} {s : Flow.Sphere}
    (h : Cluster F.ratio.val 1 L 1 (top F.ratio q n) (seed s)) :
    paddedPrice G η (Network.Flow.Frame.wrap ((w,q),n)) s ≤
      paddedPrice G η w q * sourceFee F G η L * layerRate F.ratio.val^n := by
  have he := (line_out F.ratio_ge q n).chain_out h w
  rw [reassociate] at he
  rw [paddedPrice,hr]
  exact layer_price hr hη (by positivity) (ring_price hr w q n) he.size

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
