module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The response of one marked sphere of a diagram. The templates on both
sides and their dual matrix are moved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

namespace Motor

variable {κ : Type*} {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} [Fintype κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (M : Motor F N r o)

/-- The value of one part with its template. -/
def shut (o : F.Tables) (k : Bool) (w : Fin F.ends.count) : F.Quantity o Hulled :=
  F.scale (F.read o (capped F k w) (measurable_capped k w)) F.hulled (fun _ => 1) measurable_const

/-- The terms of the response of one part whose template is moved. -/
def sideTerm (k : Bool) (w : Fin F.ends.count) :
    Option (Option (Option (Fin (word F k w).size))) → F.Quantity o (Hulled × Fin r)
  | none => F.scale (F.denseAt M.density M.density_weight N.fine (capped F k w) (measurable_capped k w)
      (opposite F N k w) (measurableSet_opposite k w) (fun _ => 1) measurable_const (fun _ => one_pos) F.hulled)
      (F.hulledRow r) (fun _ => 1) measurable_const
  | some none => F.scale (((shut o k w).pull (Prod.fst : Hulled × Fin r → Hulled) measurable_fst).weigh
      (M.drift.pull Prod.snd measurable_snd) rfl) (F.hulledRow r)
      (fun _ => -((word F k w).size : ℝ)) measurable_const
  | some (some none) => F.scale (M.away.pull
      (fun p : Hulled × Fin r => ((capped F k w p.1,hull F N p.1.2),p.2))
      ((((measurable_capped k w).comp measurable_fst).prodMk ((measurable_resize _).comp
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd)) (F.hulledRow r)
      (fun _ => if k then 1 else 0) measurable_const
  | some (some (some i)) => F.scale (M.touch.pull
      (fun p : Hulled × Fin r => (root (capped F k w p.1) (tip F k w i p.1),p.2))
      ((measurable_root.comp (((measurable_capped k w).comp measurable_fst).prodMk
        ((measurable_tip k w i).comp measurable_fst))).prodMk measurable_snd)) (F.hulledRow r)
      (fun _ => 1) measurable_const

/-- The response of one part whose template is moved. -/
def side (k : Bool) (w : Fin F.ends.count) : F.Quantity o (Hulled × Fin r) :=
  Symbol.sum (M.sideTerm k w) (F.hulledRow r) (by rintro (_ | _ | _ | i) <;> rfl)

/-- The dual matrix between an outer and an inner word. -/
def link' : F.Quantity o (Fin F.ends.count × Fin F.ends.count) := F.clamp M.dual M.dual_weight

/-- An outer and an inner word on the unit sphere, in their hull. -/
def facing (F : Frame κ) (N : Tuning κ) (q : Fin F.ends.count × Fin F.ends.count) : Hulled :=
  (F.ladder (F.ends.outer q.1) (F.ends.inner q.2) 0,hull F N Frame.unit)

/-- The response of the pairing of the templates. -/
def pairingRow : F.Quantity o ((Fin F.ends.count × Fin F.ends.count) × Fin r) :=
  F.scale (M.answer.pull (fun q => (facing F N q.1,q.2)) .of_discrete) Weight.one (fun _ => 1)
    measurable_const

/-- The response of the dual matrix, up to its sign. -/
def linkRow : F.Quantity o ((Fin F.ends.count × Fin F.ends.count) × Fin r) :=
  Symbol.sum (fun a : Fin F.ends.count × Fin F.ends.count =>
    ((M.link'.pull (fun q => (a.1,q.1.2)) .of_discrete).times
      (M.link'.pull (fun q => (q.1.1,a.2)) .of_discrete) rfl rfl).times
        (M.pairingRow.pull (fun q => (a,q.2)) .of_discrete) rfl rfl) Weight.one fun _ => rfl

end Motor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
