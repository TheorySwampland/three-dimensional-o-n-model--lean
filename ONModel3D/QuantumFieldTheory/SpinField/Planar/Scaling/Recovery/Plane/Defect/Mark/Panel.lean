module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.First

/-! Positive moments of a physical panel concatenate the marked time
intervals into a single periodic column model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Matrix Balance.Heat.Board
open Pressure.Thermal.Pillow (Tile)
open Scaling.Equator.Loop.Time.Lower
open scoped Classical Kronecker

set_option synthInstance.maxSize 1024

abbrev span (L k : ℕ) : ℕ+ := ⟨2 * L + 2 * (2 * k + 1), by omega⟩

variable {X P : Type} [Fintype X] [Fintype P]

def panel [DecidableEq X] (D : Double X) (L k n : ℕ) (e : P ≃ (Fin L → D.Ports n 1))
    (w : Matrix P P ℝ) : Matrix (D.SpinTable n × D.SpinTable n) (D.SpinTable n × D.SpinTable n) ℝ :=
  Duality.panel (D.layer n) (Layer.link (Layer.legs n) (D.diagonal n)) L k e w

def gram [DecidableEq X] (D : Double X) (L k n : ℕ) (e : P ≃ (Fin L → D.Ports n 1))
    (w : Matrix P P ℝ) : Matrix (D.SpinTable n × D.SpinTable n) (D.SpinTable n × D.SpinTable n) ℝ :=
  panel D L k n e w * (panel D L k n e w)ᵀ

set_option maxHeartbeats 1600000 in
private theorem panel_power_classical (D : Double X) (L k n : ℕ)
    (e : P ≃ (Fin L → D.Ports n 1)) (w : Matrix P P ℝ) (a : ℕ+) :
    ((gram D L k n e w) ^ a.val).trace =
      ∑ z : Fin a.val → Index P, (∏ i, (w ⊗ₖ w) (z i).1 (z i).2) *
        ∑ x, D.columns n (a * span L k).val (stack a (span L k) (fun i => word L k e (z i))) x := by
  let H : Matrix (D.SpinTable n × D.SpinTable n) (D.SpinTable n × D.SpinTable n) ℝ :=
    Layer.link (Layer.legs n) (D.diagonal n)
  have hH : Balance.reflected (D.layer n) = Hᵀ * H :=
    Layer.reflected_layer (D.weight n) (Layer.legs n)
      (Layer.openLegs n (D.bind 1) (D.bind 0)) (D.diagonal n) (D.weight_eq n)
  unfold gram panel
  rw [moment (D.layer n) H hH (D.layer_hermitian n) L k e w a]
  refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
  let t := span L k
  let words (i : Fin a.val) : Fin t.val → D.Signs n 1 := word L k e (z i)
  let p := stack a t words
  calc
    _ = (Time.interval (Time.flag (D.layer n)) (a * t).val p).trace :=
      congrArg Matrix.trace (stack_interval (Time.flag (D.layer n)) a t words).symm
    _ = _ := by
      rw [D.trace_cycle, ← (D.arrange n (a * t).val).sum_comp]
      exact Finset.sum_congr rfl fun x _ => D.cycle_columns n (a * t).val p x

set_option maxHeartbeats 1600000 in
theorem panel_power [eqX : DecidableEq X] (D : Double X) (L k n : ℕ)
    (e : P ≃ (Fin L → D.Ports n 1)) (w : Matrix P P ℝ) (a : ℕ+) :
    ((gram D L k n e w) ^ a.val).trace =
      ∑ z : Fin a.val → Index P, (∏ i, (w ⊗ₖ w) (z i).1 (z i).2) *
        ∑ x, D.columns n (a * span L k).val (stack a (span L k) (fun i => word L k e (z i))) x := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact panel_power_classical D L k n e w a

omit [Fintype X] in
set_option maxHeartbeats 1600000 in
theorem surface_power {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N))
    (L k n : ℕ) (e : P ≃ (Fin L → (Pillow.surface W H keep).Ports n 1))
    (w : Matrix P P ℝ) (a : ℕ+) :
    ((gram (Pillow.surface W H keep) L k n e w) ^ a.val).trace =
      ∑ z : Fin a.val → Index P, (∏ i, (w ⊗ₖ w) (z i).1 (z i).2) *
        ∑ v : Pillow.Pieces W H keep n (a * span L k).val,
          ∏ i, Pillow.weight W H keep (stack a (span L k) (fun j => word L k e (z j))) v i := by
  rw [panel_power]
  refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
  rw [← (Pillow.pieces W H keep).sum_comp]
  exact Finset.sum_congr rfl fun x _ => Pillow.columns_eq W H keep _ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
