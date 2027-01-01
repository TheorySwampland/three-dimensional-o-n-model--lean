module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Pane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All three summands at one marked sphere pay against the same two padded halves, with either order of evaluation and either sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

variable {side : Bool} {a₀ : Fin w.1}
open Motor (word capped hull opposite)

theorem PairCharge.swap (h : PairCharge F K c u v w) : PairCharge F K c v u w := by
  rw [PairCharge,mul_comm (F.diagram.amp v),add_comm (F.diagram.size v)]
  exact h

theorem Ample.seam_price (h : Ample F N K) (hf : Fit F) (hw : Proper F w)
    (hm : IsMark w m) {l : ℕ} (i : Fin l) (side : Bool) (hu : |c| ≤ 1) :
    let p := Motor.half F side ((w,i),m)
    let r := Motor.half F (!side) ((w,i),m)
    PairCharge F K c (pad p.1 p.2) (pad r.1 r.2) w := by
  obtain ⟨a,hc⟩ := cut_at hf hw.legal hm
  have hl := hc.seam (by linarith only [hf.protect])
  have hd := (hl.fixed F.ratio_ge F.cost_pos hu).mono F.ratio.property F.cost_pos h.bounds.seam
  cases side
  · exact PairCharge.swap (pairCharge hd)
  exact pairCharge hd

theorem Ample.edge_price (h : Ample F N K) (hf : Fit F) (hw : Proper F w)
    (hm : IsMark w m) {l : ℕ} (i : Fin l) (side : Bool) (hu : |c| ≤ 1) :
    Weight.Pays ((F.hulled.pull (Motor.half F side) (Motor.measurable_half _)).mul
      (F.hulled.pull (Motor.half F (!side)) (Motor.measurable_half _)))
      ((Motor.plain F l).pull Prod.fst measurable_fst) (fun _ => c) K ((w,i),m) :=
  h.seam_price hf hw hm i side hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
