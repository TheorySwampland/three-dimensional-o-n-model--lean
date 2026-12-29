module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Nested

/-! Extend the ball reading by orthogonal projection. The extension
is used only to differentiate identities on smaller balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Shear.Net.Window (Atom raw)
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within regionSpace regionSpace_ball)

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) (R : Spacing)

def read : Ambient Q →L[ℝ] space Q Δ := by
  let _ : CompleteSpace ↥(interior Q 0 R) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (inward s 0 R).comp (interior Q 0 R).orthogonalProjectionOnto

theorem read_ball (X : interior Q 0 R) : read s R X = inward s 0 R X := by
  let _ : CompleteSpace ↥(interior Q 0 R) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [read,ContinuousLinearMap.comp_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem read_atom (a : Atom) :
    read s R (raw s.regular.products (a.val.place Δ R 0)) =
      Shear.Net.Window.radial (normalizedKernel Q) Δ a.val :=
  (read_ball s R (place s 0 R a)).trans (inward_single s 0 R _ a rfl)

theorem read_nested {r t : Spacing} (hr : r.val = R.val * t.val) (ht : t.val ≤ 1)
    (X : interior Q 0 r) :
    read s R X = Insertion.Radial.flow (magneticExtension (normalizedKernel Q)) Δ t.val
      (inward s 0 r X) := by
  rw [← nested s 0 hr ht X]
  exact read_ball s R ⟨X.val,Shear.Net.Law.localSpace_mono _ _
    (show r.val ≤ R.val by rw [hr]; exact mul_le_of_le_one_right R.property.le ht) X.property⟩

theorem region_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point 2)} (L T : Ambient Q →L[ℝ] E)
    (h : ∀ a : Block, Within U a → L (raw s.regular.products a) = T (raw s.regular.products a))
    {X : Ambient Q} (hX : X ∈ regionSpace s.regular.products U) : L X = T X := by
  have he : regionSpace s.regular.products U ≤ (L - T).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (L - T).isClosed_ker
    rintro _ ⟨a,ha,rfl⟩
    exact sub_eq_zero.mpr (h _ ha)
  exact sub_eq_zero.mp (he hX)

theorem region_ball {X : Ambient Q} :
    X ∈ interior Q 0 R ↔ X ∈ regionSpace s.regular.products
      {y | Critical.Interaction.radius y < R.val} := by
  change X ∈ Shear.Net.localSpace (normalizedLaw Q) 0 R.val ↔ _
  simp only [regionSpace_ball s.regular.products s.regular s.moments,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
