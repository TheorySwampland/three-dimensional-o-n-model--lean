module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Model

/-! Compatibility of sign assignments before and after recording the two ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

variable {r : Region} {τ : BondState (D r)} {b : Bond (A r) → Bool}
    {σ : Node (D r) → Bool}

theorem constant_on {Ω : Finset Site} {V : Type} {ω : BondState Ω}
    {i : Fin 2} {x y : ↥Ω} (f : ↥Ω → V)
    (h : ∀ e, ω i e = true → f (Angle.start Ω e) = f (Angle.stop Ω e))
    (hc : connected ω i x.val y.val) : f x = f y := by
  let P (w : Site) := ∀ hw : w ∈ Ω, f x = f ⟨w, hw⟩
  have hp : ∀ e, ω i e = true → (P e.val.1 ↔ P (target e.val)) := by
    intro e he
    have ha := (mem_internal.mp e.property).1
    have hb := (mem_internal.mp e.property).2
    exact ⟨fun h' _ => (h' ha).trans (h e he), fun h' _ => (h' hb).trans (h e he).symm⟩
  exact ((preserve (P := P) hp hc).mp (fun _ => rfl)) y.property

theorem aligned_owner (hs : (graph (full (D r))).Aligned (flat (saved τ)) σ)
    (i : Fin 2) (x : ↥(A r)) :
    σ (i, includeSite x) = σ (project (node (restrict τ) i x)) := by
  refine constant_on (y := owner (restrict τ) i x) (fun x => σ (i, includeSite x)) ?_
    (owner_link (restrict τ) i x)
  intro e he
  rw [← restrict_saved] at he
  exact hs (includeEdge (i, e)) he

theorem include_start (e : Bond (A r)) :
    Angle.start (D r) (includeEdge e).2 = includeSite (Angle.start (A r) e.2) :=
  Subtype.ext rfl

theorem include_stop (e : Bond (A r)) :
    Angle.stop (D r) (includeEdge e).2 = includeSite (Angle.stop (A r) e.2) :=
  Subtype.ext rfl

theorem aligned_project (hs : (graph (full (D r))).Aligned (flat (saved τ)) σ)
    (e : Bond (A r)) :
    σ ((graph (full (D r))).left (includeEdge e)) =
      (σ ∘ project) ((inner (restrict τ)).left e) ∧
    σ ((graph (full (D r))).right (includeEdge e)) =
      (σ ∘ project) ((inner (restrict τ)).right e) := by
  constructor
  · change σ (e.1, Angle.start (D r) (includeEdge e).2) = _
    rw [include_start]
    exact aligned_owner hs e.1 (Angle.start (A r) e.2)
  · change σ (e.1, Angle.stop (D r) (includeEdge e).2) = _
    rw [include_stop]
    exact aligned_owner hs e.1 (Angle.stop (A r) e.2)

theorem aligned_iff (hb : Central b) :
    (graph (full (D r))).Aligned (flat (combine τ b)) σ ↔
    (graph (full (D r))).Aligned (flat (saved τ)) σ ∧
      (inner (restrict τ)).Aligned b (σ ∘ project) := by
  constructor
  · intro h
    have hs : (graph (full (D r))).Aligned (flat (saved τ)) σ :=
      fun e he => h e (saved_open τ b he)
    refine ⟨hs, fun e he => ?_⟩
    rw [← (aligned_project hs e).1, ← (aligned_project hs e).2]
    exact h _ (edge_open τ b hb he)
  rintro ⟨hs, hi⟩ e he
  by_cases hv : seen r e.2.val.1 (target e.2.val)
  · refine hs e ?_
    rw [combine_on_seen τ b e hv] at he
    simpa [flat, saved, hv] using he
  have ha : e.2.val ∈ internalBonds (A r) := mem_internal.mpr
    ⟨Classical.byContradiction fun hn => hv (.inr (.inl hn)),
     Classical.byContradiction fun hn => hv (.inr (.inr hn))⟩
  let f : Bond (A r) := (e.1, ⟨e.2.val, ha⟩)
  have hf : b f = true := (combine_edge τ b f (fun h => hv (.inl h))).symm.trans he
  exact (aligned_project hs f).1.trans ((hi _ hf).trans (aligned_project hs f).2.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
