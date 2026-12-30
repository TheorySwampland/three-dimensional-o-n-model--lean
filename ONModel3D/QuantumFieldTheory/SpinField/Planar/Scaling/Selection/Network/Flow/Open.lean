module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Open the marked spheres near a new point one after the other. An open
sphere is either dropped, or both of its sides are closed by templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

namespace Frame

variable {κ : Type*} (F : Frame κ) {r : ℕ} {o : F.Tables}

/-- The first marked sphere which meets the ball of the new point. -/
def gate (p : Place r) : Sphere :=
  markSphere F.ratio p.1 (firstMark F.protect F.ratio (p.1,p.2.1))

/-- Some marked sphere meets the ball of the new point. -/
def blocked : Set (Place r) := {p | ∃ m, (p.1,p.2.1) ∈ Blocks F.protect F.ratio m}

/-- The new point lies inside the first sphere which has to be opened. -/
def interior : Set (Place r) := {p | radius (p.2.1.1 - (F.gate p).1) < (F.gate p).2.val}

theorem measurable_spot : Measurable fun p : Place r => (p.1,p.2.1) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

theorem measurable_gate : Measurable (F.gate (r := r)) := by
  have h : Measurable fun q : ℕ × Place r => markSphere F.ratio q.2.1 q.1 :=
    measurable_from_prod_countable_right fun m =>
      (measurable_markSphere F.ratio m).comp measurable_fst
  exact h.comp (((measurable_firstMark _ _).comp measurable_spot).prodMk measurable_id)

theorem measurableSet_blocked : MeasurableSet (F.blocked (r := r)) := by
  have h : F.blocked (r := r) = ⋃ m, (fun p : Place r => (p.1,p.2.1)) ⁻¹'
      Blocks F.protect F.ratio m := by
    ext p
    simp only [mem_iUnion]
    rfl
  rw [h]
  exact .iUnion fun m => measurable_spot (measurableSet_blocks _ _ m)

theorem measurableSet_interior : MeasurableSet (F.interior (r := r)) :=
  measurableSet_lt (measurable_gap.comp ((F.measurable_gate).prodMk
    (measurable_fst.comp measurable_snd)))
    (measurable_subtypeVal.comp (measurable_snd.comp F.measurable_gate))

/-- One side of the open sphere, closed by a template. -/
def closed (w : Fin F.ends.count) : Bool → Place r → Family
  | true => fun p => join (innerPart F.ratio.val (F.gate p) p.1)
      ((F.ends.outer w).at F.ends.unit (F.gate p))
  | false => fun p => join (outerPart F.ratio.val F.ratio.property (F.gate p) p.1)
      ((F.ends.inner w).at F.ends.unit (F.gate p))

theorem measurable_closed (w : Fin F.ends.count) (k : Bool) :
    Measurable (F.closed (r := r) w k) := by
  have h : Measurable fun p : Place r => (p.1,F.gate p) := measurable_fst.prodMk F.measurable_gate
  cases k with
  | true => exact measurable_join.comp (((measurable_innerPart _).comp h).prodMk
      ((Pattern.measurable_at _ _).comp F.measurable_gate))
  | false => exact measurable_join.comp (((measurable_outerPart _ _).comp h).prodMk
      ((Pattern.measurable_at _ _).comp F.measurable_gate))

/-- The diagram without the open sphere. -/
def dropped (p : Place r) : Place r :=
  (unmark F.ratio.val F.ratio.property (F.gate p) p.1,p.2)

theorem measurable_dropped : Measurable (F.dropped (r := r)) :=
  ((measurable_unmark _ _).comp (measurable_fst.prodMk F.measurable_gate)).prodMk measurable_snd

/-- The weight of the diagram at a place. -/
def placed (r : ℕ) : Weight (Place r) := F.diagram.pull Prod.fst measurable_fst

section

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- The dual matrix between an outer word and an inner word. -/
def clamp (D : F.Quantity o (κ × κ)) (hD : D.weight = Weight.one) :
    F.Quantity o (Fin F.ends.count × Fin F.ends.count) :=
  Symbol.sum (fun i : κ => ((F.charge D hD).pull
      (fun q : Fin F.ends.count × Fin F.ends.count => (q.2,i)) .of_discrete).times
    (Symbol.constant (fun q => F.ends.left i q.1) .of_discrete
      (K := ∑ w, ‖F.ends.left i w‖) fun q =>
        Finset.single_le_sum (f := fun w => ‖F.ends.left i w‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ q.1)) rfl rfl) Weight.one fun _ => rfl

end

open scoped Classical in
/-- The terms of one opening. -/
def openTerm (E₀ E : F.Quantity o (Place r)) (K : F.Quantity o (Fin F.ends.count × Fin F.ends.count))
    (hK : K.weight = Weight.one) :
    Option (Option ((Fin F.ends.count × Fin F.ends.count) × Bool)) → F.Quantity o (Place r)
  | none => F.scale E₀ (F.placed r) (F.blockedᶜ.indicator 1)
      (measurable_one.indicator F.measurableSet_blocked.compl)
  | some none => F.scale (E.pull F.dropped F.measurable_dropped) (F.placed r) (F.blocked.indicator 1)
      (measurable_one.indicator F.measurableSet_blocked)
  | some (some (q,k)) => F.scale (((E.pull (fun p => (F.closed (cond k q.1 q.2) k p,p.2))
        ((F.measurable_closed _ k).prodMk measurable_snd)).mul
      (F.read o (F.closed (cond k q.2 q.1) !k) (F.measurable_closed _ _))).weigh
        (K.pull (fun _ => q) measurable_const) (Symbol.pull_one hK _ _)) (F.placed r)
      ((F.blocked ∩ cond k F.interior F.interiorᶜ).indicator (-1))
      (measurable_one.neg.indicator (F.measurableSet_blocked.inter (by
        cases k
        · exact F.measurableSet_interior.compl
        · exact F.measurableSet_interior)))

/-- Open at most `n` marked spheres near the new point. -/
def opened (E₀ : F.Quantity o (Place r)) (K : F.Quantity o (Fin F.ends.count × Fin F.ends.count))
    (hK : K.weight = Weight.one) : ℕ → F.Quantity o (Place r)
  | 0 => E₀
  | n+1 => Symbol.sum (F.openTerm E₀ (opened E₀ K hK n) K hK) (F.placed r) (by
      rintro (_ | _ | ⟨q,k⟩) <;> rfl)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
