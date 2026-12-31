module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Shells
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Border
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The density near a magnetic point. The component along the point itself is
removed, and the rest is the solution of a bordered system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

namespace Frame

variable {κ : Type*} (F : Frame κ) (N : Tuning κ) {r : ℕ} {o : F.Tables} {V : Family → ℝ}

/-- The weight of the rest of the diagram, without a direction. -/
def remain : Weight Rooted := F.diagram.pull rooted measurable_rooted

/-- A chain around a point with the point at the lower end, summed over its length. -/
def husks (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) : F.Quantity o Rooted :=
  F.tally (F.read o (F.husk N) (F.measurable_husk N)) F.remain G hG

/-- A chain around a point with a template at the lower end, summed over its length. -/
def stems (w : Fin F.ends.count) (S : F.Quantity o ℕ) (hS : S.weight = Weight.one) :
    F.Quantity o Rooted :=
  F.tally (F.read o (F.stem N w) (F.measurable_stem N w)) F.remain S hS

/-- The unit point with an outer template around it. -/
def sample (w : Fin F.ends.count) (c : Fin 2) : Rooted :=
  ((F.ends.outer w).at F.ends.unit (F.core N unit),(unit,c))

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- Read a quantity around the unit point with the outer templates. -/
def probe {ν : Type*} [MeasurableSpace ν] [DiscreteMeasurableSpace ν] [Countable ν]
    {Q : Type*} [MeasurableSpace Q] (X : F.Quantity o Q) (σ : Fin F.ends.count → ν → Q) :
    F.Quantity o (κ × ν) :=
  Symbol.sum (fun w : Fin F.ends.count => F.scale (X.pull (fun q : κ × ν => σ w q.2) .of_discrete)
    Weight.one (fun q => F.ends.left q.1 w) .of_discrete) Weight.one fun _ => rfl

/-- The readings of the density around the unit point. -/
def source (E : F.Quantity o (Place r)) (hE : E.weight = F.placed r) (G : F.Quantity o ℕ)
    (hG : G.weight = Weight.one) : F.Quantity o (κ × (Fin 2 × Fin r)) :=
  F.probe (F.halo N E hE G hG) fun w q => (F.sample N w q.1,q.2)

/-- The readings of the unit point itself. -/
def fixed (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) : F.Quantity o (κ × Fin 2) :=
  F.probe (F.husks N G hG) fun w c => F.sample N w c

/-- The response of the unit point: its readings by the outer templates, and
its component along the points of both colors. -/
def respond (K : F.Quantity o ((κ ⊕ Fin 2) × (κ ⊕ Fin 2))) (hK : K.weight = Weight.one)
    (X : F.Quantity o (κ × (Fin 2 × Fin r))) (hX : X.weight = Weight.one) :
    F.Quantity o ((κ ⊕ Fin 2) × (Fin 2 × Fin r)) :=
  F.act (K.pull (fun q : (κ ⊕ Fin 2) × κ => (q.1,.inl q.2)) .of_discrete) (Symbol.pull_one hK _ _)
    X hX

/-- The terms of the density near a magnetic point. -/
def contactTerm (D : F.Quantity o (κ × κ)) (hD : D.weight = Weight.one) (H : F.Quantity o (Rooted × Fin r))
    (Y : F.Quantity o ((κ ⊕ Fin 2) × (Fin 2 × Fin r))) (hY : Y.weight = Weight.one)
    (G S : F.Quantity o ℕ) (hG : G.weight = Weight.one) (hS : S.weight = Weight.one) :
    Option (Fin 2 ⊕ Fin F.ends.count) → F.Quantity o (Rooted × Fin r)
  | none => F.scale H (F.rest r) (fun _ => 1) measurable_const
  | some (.inl c) => F.scale (((F.husks N G hG).pull (fun p : Rooted × Fin r => (p.1.1,(p.1.2.1,c)))
        ((measurable_fst.comp measurable_fst).prodMk (((measurable_fst.comp measurable_snd).comp
          measurable_fst).prodMk measurable_const))).weigh
      (Y.pull (fun p => (.inr c,(p.1.2.2,p.2))) (measurable_const.prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
          (Symbol.pull_one hY _ _)) (F.rest r) (fun _ => -1) measurable_const
  | some (.inr w) => F.scale (((F.stems N w S hS).pull Prod.fst measurable_fst).weigh
      ((F.charge (F.act D hD (Y.pull (fun q : κ × (Fin 2 × Fin r) => (.inl q.1,q.2)) .of_discrete)
          (Symbol.pull_one hY _ _)) rfl).pull (fun p : Rooted × Fin r => (w,(p.1.2.2,p.2)))
        (measurable_const.prodMk ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          measurable_snd))) rfl) (F.rest r) (fun _ => 1) measurable_const

/-- The density near a magnetic point, without the component along the point. -/
def contact (D : F.Quantity o (κ × κ)) (hD : D.weight = Weight.one) (H : F.Quantity o (Rooted × Fin r))
    (Y : F.Quantity o ((κ ⊕ Fin 2) × (Fin 2 × Fin r))) (hY : Y.weight = Weight.one)
    (G S : F.Quantity o ℕ) (hG : G.weight = Weight.one) (hS : S.weight = Weight.one) :
    F.Quantity o (Rooted × Fin r) :=
  Symbol.sum (F.contactTerm N D hD H Y hY G S hG hS) (F.rest r) (by
    rintro (_ | c | w) <;> rfl)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
