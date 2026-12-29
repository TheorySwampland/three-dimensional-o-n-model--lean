module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Slot

/-! Moving a local table and its sphere together preserves the full
radial vector. On magnetic words the normalized tests agree exactly.
Their finite linear combinations are dense in the interior space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Shear.Net.Window (Atom radial placed_total reflected_isometry)
open Stress.Shear.Net
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_apply)
open Stress.Shear.Net.Packet (inclusion inclusion_dense linear_apply)
open Annulus.Symmetry.Physical.Translation (shift shift_raw test)
open scoped Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) {r : Spacing}

private theorem move_placed (x : Point 2) (a : Atom) :
    shift s x (Window.placed s.regular.products Δ 0 r a) = Window.placed s.regular.products Δ x r a := by
  have ht : test x ∘ (placeTest Δ r 0 ∘ a.val.f) = placeTest Δ r x ∘ a.val.f := by
    funext i
    apply SchwartzMap.ext
    intro y
    change placeTest Δ r 0 (a.val.f i) (y-x) = placeTest Δ r x (a.val.f i) y
    rw [placeTest_apply,placeTest_apply,sub_zero]
  rw [Window.placed,shift_raw,Window.placed]
  simp only [Block.place,Block.map,ht]

private theorem transport (x : Point 2) (u : Radial.interior Q 0 r) :
    ∃ F : Radial.interior Q x r, F.val = shift s x u.val ∧
      Radial.inward s x r F = Radial.inward s 0 r u := by
  have ht (z : Point 2) : Radial.interior Q z r =
      (Submodule.span ℝ (Set.range (Window.placed s.regular.products Δ z r))).topologicalClosure :=
    placed_total s.regular s.moments Δ z r
  have he (p) : shift s x (inclusion (ht 0) p).val = (inclusion (ht x) p).val := by
    change shift s x (Finsupp.linearCombination ℝ (Window.placed s.regular.products Δ 0 r) p) =
      Finsupp.linearCombination ℝ (Window.placed s.regular.products Δ x r) p
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,move_placed]
  have hc : IsClosed (Radial.interior Q x r : Set (Radial.Ambient Q)) := by
    rw [ht x]
    exact Submodule.isClosed_topologicalClosure _
  have hm (w : Radial.interior Q 0 r) : shift s x w.val ∈ Radial.interior Q x r := by
    refine (inclusion_dense (ht 0)).induction_on
      (p := fun z => shift s x z.val ∈ Radial.interior Q x r) w
      (hc.preimage ((shift s x).continuous.comp continuous_subtypeVal)) fun p => ?_
    rw [he]
    exact (inclusion (ht x) p).property
  let T := ((shift s x).toContinuousLinearMap.comp (Radial.interior Q 0 r).subtypeL).codRestrict
    (Radial.interior Q x r) hm
  refine ⟨T u,rfl,?_⟩
  refine (inclusion_dense (ht 0)).induction_on (p := fun y =>
    Radial.inward s x r (T y) = Radial.inward s 0 r y) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
  rw [show T (inclusion (ht 0) p) = inclusion (ht x) p from Subtype.ext (he p)]
  let V := fun a : Atom => radial (normalizedKernel Q) Δ a.val
  change Stress.Shear.Net.Packet.linear (ht x) V (inclusion (ht x) p) =
    Stress.Shear.Net.Packet.linear (ht 0) V (inclusion (ht 0) p)
  rw [linear_apply (ht x) (reflected_isometry s.regular.products s.normalized x r) (Radial.cross s x r),
    linear_apply (ht 0) (reflected_isometry s.regular.products s.normalized 0 r) (Radial.cross s 0 r)]

theorem offset {H : Field 2 → ℝ} (h : Annulus.Local r H) (x : Point 2) :
    ∃ f : Radial.interior Q x r,
      f.val =ᵐ[(normalizedLaw Q).toMeasure] H ∘ Annulus.move x ∧
      Radial.inward s x r f = h.read s := by
  obtain ⟨f,hf,he⟩ := transport s x (h.vector s)
  refine ⟨f,?_,he⟩
  have hp := Annulus.move_preserving s.normalized x
  rw [hf]
  exact (Lp.coeFn_compMeasurePreserving _ hp).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (h.represents s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
