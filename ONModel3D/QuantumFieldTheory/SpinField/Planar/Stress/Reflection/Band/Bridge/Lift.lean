module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Cutset

/-! Lift every sign assignment vanishing on the exposed end components through the observed bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

open Classical
variable {r : Region} {τ : BondState (D r)} {ρ : BondState (A r)} {i : Fin 2}
    {b : Bond (A r) → Bool} {ζ : Node (A r) → Bool}

def paint (ρ : BondState (A r)) (ζ : Node (A r) → Bool) (i : Fin 2) (x : Site) : Bool :=
  if hx : x ∈ A r then
    if Rim ρ i x then false else ζ (node ρ i ⟨x,hx⟩)
  else false

def extendSigns (ρ : BondState (A r)) (ζ : Node (A r) → Bool) (x : Node (D r)) : Bool :=
  paint ρ ζ x.1 x.2.val

theorem paint_outside (ρ : BondState (A r)) (ζ : Node (A r) → Bool)
    (i : Fin 2) {x y : Site} (hxy : dist x y ≤ 1) (hy : y ∉ A r) :
    paint ρ ζ i x = false := by
  by_cases hx : x ∈ A r
  · have hr : Rim ρ i x := ⟨x, touch hx hy hxy, refl _ _ _⟩
    simp [paint, hx, hr]
  simp [paint, hx]

theorem paint_equal {x y : Site} (hx : x ∈ A r) (hy : y ∈ A r)
    (h : connected (record r.s r.L ρ) i x y) :
    paint ρ ζ i x = paint ρ ζ i y := by
  have he : owner ρ i ⟨x,hx⟩ = owner ρ i ⟨y,hy⟩ := owner_eq h
  simp only [paint, dite_eq_left hx, dite_eq_left hy, rim_iff h, node, he]

theorem extend_saved (τ : BondState (D r)) (ζ : Node (A r) → Bool) :
    (graph (full (D r))).Aligned (flat (saved τ)) (extendSigns (restrict τ) ζ) := by
  intro e he
  change paint (restrict τ) ζ e.1 e.2.val.1 = paint (restrict τ) ζ e.1 (target e.2.val)
  have hxy := norm_step e.2.val
  by_cases hx : e.2.val.1 ∈ A r
  · by_cases hy : target e.2.val ∈ A r
    · refine paint_equal hx hy ?_
      have ha : e.2.val ∈ internalBonds (A r) := mem_internal.mpr ⟨hx,hy⟩
      rw [← restrict_saved]
      exact Relation.EqvGen.rel _ _ ⟨⟨e.2.val,ha⟩, he, rfl, rfl⟩
    rw [paint_outside _ _ _ hxy hy]
    simp [paint, hy]
  rw [paint_outside _ _ _ (show dist (target e.2.val) e.2.val.1 ≤ 1 by rwa [dist_comm]) hx]
  simp [paint, hx]

theorem extend_center (hz : ∀ x ∈ cutset ρ, ζ x = false) (i : Fin 2)
    (x : ↥(A r)) {y : Site} (hxy : dist x.val y ≤ 1) (he : ¬retain r.s r.L x.val y) :
    extendSigns ρ ζ (project (node ρ i x)) = ζ (node ρ i x) := by
  change paint ρ ζ i (owner ρ i x).val = _
  rw [paint, dite_eq_left (owner ρ i x).property, ← rim_iff (owner_link ρ i x)]
  split
  · exact (hz _ (rim_cutset hxy he ‹_›)).symm
  · change ζ (i, owner ρ i (owner ρ i x)) = ζ (i, owner ρ i x)
    rw [owner_idem]

theorem lift_exists (τ : BondState (D r)) (hb : Central b)
    (hz : ∀ x ∈ cutset (restrict τ), ζ x = false) :
    ∃ σ, (graph (full (D r))).Aligned (flat (saved τ)) σ ∧
      (inner (restrict τ)).Aligned b (fun x => ζ x ^^ σ (project x)) := by
  refine ⟨_, extend_saved τ ζ, ?_⟩
  intro e he
  have hd : ¬retain r.s r.L e.2.val.1 (target e.2.val) :=
    fun h => Bool.false_ne_true ((hb e h).symm.trans he)
  have h₁ := extend_center hz e.1 (Angle.start _ e.2) (norm_step e.2.val) hd
  have h₂ := extend_center hz e.1 (Angle.stop _ e.2)
    (show dist (target e.2.val) e.2.val.1 ≤ 1 by rw [dist_comm]; exact norm_step _)
    (mt retain_comm.mpr hd)
  simp only [inner, h₁, h₂, Bool.xor_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
