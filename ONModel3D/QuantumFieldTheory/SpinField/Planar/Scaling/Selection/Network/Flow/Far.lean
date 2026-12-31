module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Outside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The density far away from a diagram. The vacuum component is removed, and
the rest is the solution of a bordered system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

namespace Frame

variable {κ : Type*} (F : Frame κ) (N : Tuning κ) {r : ℕ} {o : F.Tables}

/-- The constant factor one, compensated by the powers of the ratio. -/
def flat (o : F.Tables) : F.Quantity o ℕ :=
  Symbol.constant (fun n => (F.ratio.val^n)⁻¹) .of_discrete (K := 1) fun n => by
    have h : 0 < F.ratio.val^n := pow_pos F.ratio.property n
    rw [Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ F.ratio_ge)

/-- The weight of a diagram in a hull. -/
def hulled : Weight Hulled := F.diagram.pull (fun p => pad p.1 p.2) measurable_pad

/-- An outer template beyond a diagram, summed over the marked spheres
between them, with or without the diagram. -/
def crest (o : F.Tables) (w : Fin F.ends.count) : Bool → F.Quantity o Hulled
  | true => F.tally (F.read o (fun p => join p.1.1 (F.crown w p))
      (measurable_join.comp ((measurable_fst.comp measurable_fst).prodMk (F.measurable_crown w))))
      F.hulled (F.flat o) rfl
  | false => F.tally (F.read o (F.crown w) (F.measurable_crown w)) Weight.one (F.flat o) rfl

/-- An outer template beyond a diagram, minus the product with the value of
the diagram. -/
def swing (o : F.Tables) (w : Fin F.ends.count) : F.Quantity o Hulled :=
  Symbol.sum (fun k : Bool => cond k (F.crest o w true)
    (F.scale ((F.read o Prod.fst measurable_fst).weigh (F.crest o w false) rfl) F.hulled
      (fun _ => -1) measurable_const)) F.hulled fun k => by cases k <;> rfl

/-- The density beyond an inner template in the unit hull. -/
def tail (E : F.Quantity o (Place r)) (hE : E.weight = F.placed r) :
    F.Quantity o (Fin F.ends.count × Fin r) :=
  Symbol.sum (fun w : Fin F.ends.count => F.scale
    ((F.exterior N E hE (F.flat o) rfl (F.core' w) (F.measurable_core' w) id measurable_id 1
      Weight.one).pull (fun q : Fin F.ends.count × Fin r => (unit,q.2)) .of_discrete) Weight.one
    (fun q => if q.1 = w then 1 else 0) .of_discrete) Weight.one fun _ => rfl

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- The vacuum component of the outer templates. -/
def hollowed (o : F.Tables) : F.Quantity o (κ × Fin 1) :=
  Symbol.sum (fun w : Fin F.ends.count => F.scale ((F.crest o w false).pull
      (fun _ : κ × Fin 1 => ((⟨0,Fin.elim0⟩ : Family),unit)) measurable_const) Weight.one
    (fun q => F.ends.left q.1 w) .of_discrete) Weight.one fun _ => rfl

omit [Fintype κ] in
/-- A finite table of constants. -/
def fixedTable {I : Type*} [MeasurableSpace I] [DiscreteMeasurableSpace I] [Fintype I] (o : F.Tables)
    (c : I → ℝ) : F.Quantity o I :=
  Symbol.constant c .of_discrete (K := ∑ i, ‖c i‖) fun i =>
    Finset.single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- The coefficients of the outer templates in the far density. -/
def reply (D : F.Quantity o (κ × κ)) (hD : D.weight = Weight.one)
    (K : F.Quantity o ((κ ⊕ Fin 1) × (κ ⊕ Fin 1))) (hK : K.weight = Weight.one)
    (X : F.Quantity o (Fin F.ends.count × Fin r)) (hX : X.weight = Weight.one) :
    F.Quantity o (Fin F.ends.count × Fin r) :=
  F.act (F.fixedTable o fun q : Fin F.ends.count × κ => F.ends.left q.2 q.1) rfl
    (F.act (K.pull (fun q : κ × κ => (.inl q.2,.inl q.1)) .of_discrete) (Symbol.pull_one hK _ _)
      (F.act (D.pull Prod.swap .of_discrete) (Symbol.pull_one hD _ _)
        (F.act (F.fixedTable o fun q : κ × Fin F.ends.count => F.ends.right q.1 q.2) rfl X hX)
          rfl) rfl) rfl

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
