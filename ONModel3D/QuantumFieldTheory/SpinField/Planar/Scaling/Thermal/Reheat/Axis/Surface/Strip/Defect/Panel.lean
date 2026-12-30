module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Panel

/-! The Gram moments concatenate the thermal columns into one periodic array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark

open Matrix
open Planar.Recovery.Plane.Balance (reflected)
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Defect.Mark (Index span stack word)
open scoped Classical Kronecker

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Pillow (Tile)
open Planar.Recovery.Plane.Defect.Mark (moment stack_interval)
open Equator.Loop.Time.Lower

set_option synthInstance.maxSize 1024

variable {X P : Type} [Fintype X] [Fintype P]

def panel [DecidableEq X] (D : Double X) (L k n : ℕ) (e : P ≃ (Fin L → D.Ports n 1))
    (w : Matrix P P ℝ) : Matrix (D.SpinTable n × D.SpinTable n) (D.SpinTable n × D.SpinTable n) ℝ :=
  Duality.panel (Strip.Board.Double.layer β D n)
    (Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β D n)) L k e w

def gram [DecidableEq X] (D : Double X) (L k n : ℕ) (e : P ≃ (Fin L → D.Ports n 1))
    (w : Matrix P P ℝ) : Matrix (D.SpinTable n × D.SpinTable n) (D.SpinTable n × D.SpinTable n) ℝ :=
  panel β D L k n e w * (panel β D L k n e w)ᵀ

set_option maxHeartbeats 1600000 in
private theorem panel_power_classical (D : Double X) (L k n : ℕ)
    (e : P ≃ (Fin L → D.Ports n 1)) (w : Matrix P P ℝ) (a : ℕ+) :
    ((gram β D L k n e w) ^ a.val).trace =
      ∑ z : Fin a.val → Index P, (∏ i, (w ⊗ₖ w) (z i).1 (z i).2) *
        ∑ x, Strip.Board.Double.columns β D n (a * span L k).val (stack a (span L k) (fun i => word L k e (z i))) x := by
  let H : Matrix (D.SpinTable n × D.SpinTable n) (D.SpinTable n × D.SpinTable n) ℝ :=
    Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β D n)
  have hH : reflected (Strip.Board.Double.layer β D n) = Hᵀ * H :=
    Layer.reflected_layer (Strip.Board.Double.weight β D n) (Strip.Board.Layer.legs β n)
      (Strip.Board.Layer.openLegs β n (D.bind 1) (D.bind 0)) (Strip.Board.Double.diagonal β D n)
      (Strip.Board.Double.weight_eq β D n)
  unfold gram panel
  rw [moment (Strip.Board.Double.layer β D n) H hH (Strip.Board.Double.layer_hermitian β D n) L k e w a]
  refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
  let t := span L k
  let words (i : Fin a.val) : Fin t.val → D.Signs n 1 := word L k e (z i)
  let p := stack a t words
  calc
    _ = (Time.interval (Time.flag (Strip.Board.Double.layer β D n)) (a * t).val p).trace :=
      congrArg Matrix.trace (stack_interval (Time.flag (Strip.Board.Double.layer β D n)) a t words).symm
    _ = _ := by
      rw [Strip.Board.Double.trace_cycle β, ← (D.arrange n (a * t).val).sum_comp]
      exact Finset.sum_congr rfl fun x _ => Strip.Board.Double.cycle_columns β D n (a * t).val p x

set_option maxHeartbeats 1600000 in
theorem panel_power [eqX : DecidableEq X] (D : Double X) (L k n : ℕ)
    (e : P ≃ (Fin L → D.Ports n 1)) (w : Matrix P P ℝ) (a : ℕ+) :
    ((gram β D L k n e w) ^ a.val).trace =
      ∑ z : Fin a.val → Index P, (∏ i, (w ⊗ₖ w) (z i).1 (z i).2) *
        ∑ x, Strip.Board.Double.columns β D n (a * span L k).val (stack a (span L k) (fun i => word L k e (z i))) x := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact panel_power_classical β D L k n e w a

omit [Fintype X] in
set_option maxHeartbeats 1600000 in
theorem surface_power {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N))
    (L k n : ℕ) (e : P ≃ (Fin L → (Pillow.surface W H keep).Ports n 1))
    (w : Matrix P P ℝ) (a : ℕ+) :
    ((gram β (Pillow.surface W H keep) L k n e w) ^ a.val).trace =
      ∑ z : Fin a.val → Index P, (∏ i, (w ⊗ₖ w) (z i).1 (z i).2) *
        ∑ v : Pillow.Pieces W H keep n (a * span L k).val,
          ∏ i, Strip.Board.Pillow.weight β W H keep (stack a (span L k) (fun j => word L k e (z j))) v i := by
  rw [panel_power]
  refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
  rw [← (Pillow.pieces W H keep).sum_comp]
  exact Finset.sum_congr rfl fun x _ => Strip.Board.Pillow.columns_eq β W H keep _ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark
end
