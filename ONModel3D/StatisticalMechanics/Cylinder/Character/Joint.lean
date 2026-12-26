module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Group
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Tactic

/-! Simultaneous diagonalization for a possibly infinite commuting
family of symmetric operators on a finite-dimensional carrier.
Only the collected basis has to be indexed by a finite set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

theorem joint_basis (T : J → Module.End ℂ V)
    (hs : ∀ j, (T j).IsSymmetric) (hc : ∀ j k, Commute (T j) (T k)) :
    ∃ (ι : Type) (_ : Fintype ι) (e : OrthonormalBasis ι ℂ V),
      ∀ j i, ∃ c : ℂ, T j (e i) = c • e i := by
  classical
  let S : (J → ℂ) → Submodule ℂ V := fun a => ⨅ j, Module.End.eigenspace (T j) (a j)
  have hd : DirectSum.IsInternal S :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hs (fun j k _ => hc j k)
  have ho := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  let v (a : J → ℂ) := stdOrthonormalBasis ℂ (S a)
  let b := hd.collectedBasis (fun a => (v a).toBasis)
  have hb : Orthonormal ℂ b := by
    refine DirectSum.IsInternal.collectedBasis_orthonormal ho hd (fun a => ?_)
    simpa only [OrthonormalBasis.coe_toBasis] using (v a).orthonormal
  let ι := Σ a, Fin (Module.finrank ℂ (S a))
  have : Finite ι := Module.Finite.finite_basis b
  let : Fintype ι := Fintype.ofFinite _
  refine ⟨ι,inferInstance,b.toOrthonormalBasis hb,fun j i => ⟨i.1 j,?_⟩⟩
  rw [Module.Basis.coe_toOrthonormalBasis]
  have hm : b i ∈ S i.1 := by
    unfold b
    rw [DirectSum.IsInternal.collectedBasis_coe]
    exact Submodule.coe_mem _
  exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hm j)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
