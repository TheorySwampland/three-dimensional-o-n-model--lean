module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Aligned

/-! Open paths in the observed graph are exactly links between their contracted representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

variable {r : Region} {τ : BondState (D r)} {b : Bond (A r) → Bool}
    {i j : Fin 2} {x y : ↥(A r)}

abbrev localState (τ : BondState (D r)) (b : Bond (A r) → Bool) :=
  restrict (combine τ b)

theorem linked_of_connected (hc : connected (localState τ b) i x.val y.val) :
    (inner (restrict τ)).Linked b (node (restrict τ) i x) (node (restrict τ) i y) := by
  intro ζ hz
  refine constant_on (fun z => ζ (node (restrict τ) i z)) ?_ hc
  intro e he
  by_cases h : retain r.s r.L e.val.1 (target e.val)
  · have ho : recState (combine τ b) i e = true := (record_true e).mpr ⟨h,he⟩
    rw [rec_combine] at ho
    have hh : owner (restrict τ) i (Angle.start (A r) e) =
        owner (restrict τ) i (Angle.stop (A r) e) :=
      owner_eq (Relation.EqvGen.rel _ _ ⟨e,ho,rfl,rfl⟩)
    simp only [node, hh]
  exact hz (i,e) ((combine_edge τ b (i,e) h).symm.trans he)

theorem local_owner (τ : BondState (D r)) (b : Bond (A r) → Bool)
    (i : Fin 2) (x : ↥(A r)) :
    connected (localState τ b) i x.val (owner (restrict τ) i x).val := by
  have h := owner_link (restrict τ) i x
  change connected (recState τ) _ _ _ at h
  rw [← rec_combine τ b] at h
  exact record_sub h

theorem local_edge (τ : BondState (D r)) (hb : Central b)
    (e : Bond (A r)) (he : b e = true) :
    connected (localState τ b) e.1 ((inner (restrict τ)).left e).2.val
      ((inner (restrict τ)).right e).2.val := by
  refine trans (symm (local_owner τ b e.1 (Angle.start _ e.2)))
    (trans ?_ (local_owner τ b e.1 (Angle.stop _ e.2)))
  exact Relation.EqvGen.rel _ _ ⟨e.2, edge_open τ b hb he, rfl, rfl⟩

theorem connected_of_linked (hb : Central b)
    (h : (inner (restrict τ)).Linked b (node (restrict τ) i x) (node (restrict τ) j y)) :
    j = i ∧ connected (localState τ b) i x.val y.val := by
  let P (z : Node (A r)) := z.1 = i ∧ connected (localState τ b) i x.val z.2.val
  have hp : ∀ e, b e = true →
      (P ((inner (restrict τ)).left e) ↔ P ((inner (restrict τ)).right e)) := by
    intro e he
    unfold P
    refine and_congr_right fun hi => ?_
    have hc := local_edge τ hb e he
    change e.1 = i at hi
    rw [hi] at hc
    exact ⟨fun h' => trans h' hc, fun h' => trans h' (symm hc)⟩
  obtain ⟨hji, hc⟩ := (h.preserves P hp).mp ⟨rfl, local_owner τ b i x⟩
  change j = i at hji
  subst j
  exact ⟨rfl, trans hc (symm (local_owner τ b i y))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
