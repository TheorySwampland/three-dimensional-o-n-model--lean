module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Marginal

/-! Extract a connected segment of an ambient crossing using only the bonds in an annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)

open XY.Current (mem_internal internal_mono)
open Band.Bridge (norm_step move_box box_mono)

variable {W A : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site} {s L : ℕ}

theorem lift_segment (h : W ⊆ A) (hc : connected (Band.subtable h ω) i x y) :
    connected ω i x y := by
  induction hc with
  | rel _ _ he =>
    obtain ⟨e, he', rfl, rfl⟩ := he
    exact Relation.EqvGen.rel _ _ ⟨⟨e.val, internal_mono h e.property⟩, he', rfl, rfl⟩
  | refl => exact Band.refl _ _ _
  | symm _ _ _ ih => exact Band.symm ih
  | trans _ _ _ _ _ ih ih' => exact Band.trans ih ih'

/-- A crossing has a subpath from the last visit to the inner wall to the
first visit to the outer wall. Its inner endpoint belongs to the same
ambient component as the original starting vertex. -/
theorem segment (h : W ⊆ A) (hc : connected ω i x y)
    (hs : 1 ≤ s) (hL : s < L) (hw : box L \ box (s - 1) ⊆ W)
    (hx : x ∈ box (s - 1)) (hy : y ∉ box (L - 1)) :
    ∃ a ∈ cubeWall s, connected ω i x a ∧
      ∃ b ∈ cubeWall L, connected (Band.subtable h ω) i a b := by
  by_contra hmiss
  let P (v : Site) := connected ω i x v ∧ v ∈ box (L - 1) ∧
    (v ∈ box (s - 1) ∨ ∃ a ∈ cubeWall s, connected (Band.subtable h ω) i a v)
  have advance {v w : Site} (he : connected ω i v w) (hd : dist v w ≤ 1)
      (edge : v ∈ W → w ∈ W → connected (Band.subtable h ω) i v w) (hv : P v) :
      P w := by
    have hxw := Band.trans hv.1 he
    have hsmall : box (s - 1) ⊆ box (L - 1) := box_mono (by omega)
    by_cases hwin : w ∈ box (s - 1)
    · exact ⟨hxw, hsmall hwin, .inl hwin⟩
    have hwL := move_box (by omega : 1 ≤ L) hv.2.1 hd
    have cross : ∃ a ∈ cubeWall s, connected (Band.subtable h ω) i a w := by
      by_cases hvin : v ∈ box (s - 1)
      · exact ⟨w, Finset.mem_sdiff.mpr ⟨move_box hs hvin hd, hwin⟩, Band.refl _ _ _⟩
      obtain ⟨a, ha, hav⟩ := hv.2.2.resolve_left hvin
      exact ⟨a, ha, Band.trans hav (edge
        (hw (Finset.mem_sdiff.mpr ⟨box_mono (Nat.sub_le L 1) hv.2.1, hvin⟩))
        (hw (Finset.mem_sdiff.mpr ⟨hwL, hwin⟩)))⟩
    refine ⟨hxw, ?_, .inr cross⟩
    by_contra hn
    obtain ⟨a, ha, haw⟩ := cross
    exact hmiss ⟨a, ha, Band.trans hxw (Band.symm (lift_segment h haw)),
      w, Finset.mem_sdiff.mpr ⟨hwL, hn⟩, haw⟩
  have closed (e : ↥(internalBonds A)) (he : ω i e = true) :
      P e.val.1 ↔ P (target e.val) := by
    have edge (hv : e.val.1 ∈ W) (hw' : target e.val ∈ W) :
        connected (Band.subtable h ω) i e.val.1 (target e.val) :=
      Relation.EqvGen.rel _ _ ⟨⟨e.val, mem_internal.mpr ⟨hv, hw'⟩⟩, he, rfl, rfl⟩
    have hop : connected ω i e.val.1 (target e.val) :=
      Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
    exact ⟨advance hop (norm_step e.val) edge,
      advance (Band.symm hop) (by rw [dist_comm]; exact norm_step e.val)
        (fun u v => Band.symm (edge v u))⟩
  have hp : P x :=
    ⟨Band.refl _ _ _, box_mono (by omega : s - 1 ≤ L - 1) hx, .inl hx⟩
  exact hy (((Band.preserve (P := P) closed hc).mp hp).2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
