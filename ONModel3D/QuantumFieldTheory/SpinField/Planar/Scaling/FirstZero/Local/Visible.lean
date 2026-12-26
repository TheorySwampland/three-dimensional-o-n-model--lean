module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Visible.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Visible.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Shift

/-! Move a visible point together with its witnessing source. The
strict margin on the original supports keeps every sufficiently small
translate inside the same admissible patch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Collision Filter QFTInfra.Foundation
open scoped Topology

theorem open_visible {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {q : Orbit.Cycle} {D : Set (Point 2)} {A : Source} {ε : ℝ}
    (h : Orbit.Selected ν S z μ Δ q) (ho : IsOpen D) (hne : D.Nonempty)
    (ha : SupportedIn D A) (he : 0 < ε) :
    ∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ V ⊆ D ∧ ∀ x ∈ V, OpenAt μ D A ε x := by
  obtain ⟨B,hB,hpos,hp,x,hx,hv⟩ := visible_center h ho hne ha he
  have hb := (supported_of_patch ha hB).valid
  have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa only [id_eq, sub_self] using
      (tendsto_id (x := 𝓝 x)).sub_const x
  have hs : ∀ᶠ y in 𝓝 x, y ∈ D ∧ OpenAt μ D A ε y := by
    filter_upwards [ho.mem_nhds hx, ht.eventually (patch_shift ho ha hB hpos)] with y hy hy'
    refine ⟨hy, shift (y - x) B, hy', hp.trans_eq (first_shift h.toSample hb _).symm, ?_⟩
    simpa only [add_sub_cancel] using hv.translate h.toSample hb (y - x)
  obtain ⟨V,hV,hopen,hxV⟩ := mem_nhds_iff.mp hs
  exact ⟨V,hopen,⟨x,hxV⟩,fun _ hy => (hV hy).1,fun _ hy => (hV hy).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
