module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! Control the original anchor and the translated center in the same continuous coordinates as the calibrated pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Network Critical Real
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture
open Magnetic.Word.Geometry (scene Ready)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Survey (Index)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone}
    {u : Contact.Words t} {j : ℕ} {ε R K W : ℝ} {x : Point 2}

local notation "p₀" => Contact.marks b t j u
local notation "a₀" => Subtype.val (Signal.step F j)
local notation "z₀" => Density.Graph.Limb.origin t

theorem anchor_norm (hu : Ready ε t j u) (i : Index p₀) :
    ‖Middle.Reference.anchor t j (List.get p₀ i).1-z₀‖ ≤ 9*F.period+a₀ := by
  rw [Middle.Reference.anchor,add_sub_cancel_left,Target.at_index hu i]
  let p := Signal.place F.ratio.val (scene t) (Target.atom u i)
  have hp := Collision.rounded_dist (Signal.step F j) p
  have hq : ‖p‖ ≤ 9*F.period := (Collision.norm_le_radius p).trans
    (Signal.place_le t (Target.atom u i) (hu.safe.allowed _ (Target.atom_mem i)))
  change ‖Collision.rounded (Signal.step F j) p‖ ≤ _
  rw [dist_eq_norm] at hp
  exact (norm_le_norm_sub_add _ p).trans ((add_le_add hp hq).trans_eq (add_comm ..))

theorem radius_price (hu : Ready ε t j u) (i : Index p₀) (hW : 1 ≤ W)
    (hx : ‖x‖ ≤ R) (hU : R+9*F.period+3*a₀ ≤ exp (K*W)) :
    let y := Middle.Reference.anchor t j (List.get p₀ i).1
    QFTInfra.Foundation.radius (y-z₀) ≤ exp ((K+1)*W) ∧
    QFTInfra.Foundation.radius (y+x-z₀) ≤ exp ((K+1)*W) := by
  intro y
  have h : ‖y-z₀‖ ≤ 9*F.period+a₀ := anchor_norm hu i
  have ha : 0 < (Signal.step F j).val := (Signal.step F j).property
  have hb (z : Point 2) (hz : ‖z‖ ≤ exp (K*W)) :
      QFTInfra.Foundation.radius z ≤ exp ((K+1)*W) := by
    rw [add_mul,one_mul,exp_add,mul_comm (exp _) (exp _)]
    exact (Collision.Ring.radius_le_two_norm _).trans
      (mul_le_mul (by linarith only [hW,add_one_le_exp W]) hz (norm_nonneg _) (exp_pos _).le)
  have h₀ : 0 ≤ R := (norm_nonneg x).trans hx
  refine ⟨hb _ (by linarith only [h,hU,h₀,ha]),hb _ ?_⟩
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add h hx).trans (by linarith only [hU,ha]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
