module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Linear

/-! The center coordinates use the orthonormal basis supplied by the
low packet on the fixed eigenspace of the finite channel symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical
open Annulus.Symmetry (fixedEigen)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Setup v r)

def orthonormalBasis : OrthonormalBasis (Fin r) ℝ (fixedEigen v.system v.orthogonal 3) := by
  let z (i : Fin r) : fixedEigen v.system v.orthogonal 3 := ⟨s.vector i,s.mode i⟩
  have hz : Orthonormal ℝ z :=
    orthonormal_iff_ite.mpr (fun i j => orthonormal_iff_ite.mp s.orthonormal i j)
  refine OrthonormalBasis.mkOfOrthogonalEqBot hz (le_antisymm ?_ bot_le)
  intro x hx
  change x = 0
  refine Subtype.ext (s.complete x.val x.property (fun i => ?_))
  exact (Submodule.mem_orthogonal' _ x).mp hx (z i)
    (Submodule.subset_span (Set.mem_range_self i))

@[simp] theorem orthonormalBasis_vector (i : Fin r) :
    (s.orthonormalBasis i).val = s.vector i := by
  simp [orthonormalBasis]

theorem orthonormalBasis_state (u : Fin r → ℝ) (i : Fin r) :
    s.orthonormalBasis.toBasis.repr ⟨s.state u,s.state_mode u⟩ i = u i := by
  rw [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,real_inner_comm]
  change ⟪s.state u,(s.orthonormalBasis i).val⟫ = u i
  rw [s.orthonormalBasis_vector,s.state_read]

include s in
theorem finrank_eq :
    Module.finrank ℝ (fixedEigen v.system v.orthogonal 3) = r := by
  rw [Module.finrank_eq_card_basis s.orthonormalBasis.toBasis,Fintype.card_fin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
