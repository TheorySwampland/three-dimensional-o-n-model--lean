module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Compact
public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Symmetry

/-! Each nonzero transfer eigenvalue has the same finite multiplicity
on continuous waves as on the Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

open Module.End

variable {z : ℂ}

theorem lift_eigen_iff (f : Wave N L) :
    T N L β (lift f) = z • lift f ↔ B N L β f = z • f := by
  rw [T_lift, ← map_smul, (lift_injective N L).eq_iff]

theorem continuous_rep {x : Space N L} (hz : z ≠ 0) (hx : T N L β x = z • x) :
    ∃ f : Wave N L, lift f = x ∧ B N L β f = z • f := by
  let f := z⁻¹ • smooth N L β x
  have hf : lift f = x := by
    rw [show lift f = z⁻¹ • T N L β x from map_smul lift _ _, hx, inv_smul_smul₀ hz]
  exact ⟨f,hf,(lift_eigen_iff f).mp (by rw [hf,hx])⟩

def eigMap (N L : ℕ+) (β : ℝ) (z : ℂ) :
    eigenspace (B N L β) z →ₗ[ℂ] eigenspace (T N L β).toLinearMap z where
  toFun f := ⟨lift f.val, mem_eigenspace_iff.mpr
    ((lift_eigen_iff f.val).mpr (mem_eigenspace_iff.mp f.property))⟩
  map_add' f g := Subtype.ext (map_add lift f.val g.val)
  map_smul' c f := Subtype.ext (map_smul lift c f.val)

theorem eigMap_bijective (N L : ℕ+) (β : ℝ) (hz : z ≠ 0) :
    Function.Bijective (eigMap N L β z) := by
  refine ⟨fun _ _ h => Subtype.ext (lift_injective N L (congrArg Subtype.val h)), fun x => ?_⟩
  obtain ⟨f,hf,he⟩ := continuous_rep (β := β) hz (mem_eigenspace_iff.mp x.property)
  exact ⟨⟨f,mem_eigenspace_iff.mpr he⟩,Subtype.ext hf⟩

/-- The continuous and Hilbert eigenspaces coincide away from zero. -/
def eigEquiv (N L : ℕ+) (β : ℝ) (hz : z ≠ 0) :
    eigenspace (B N L β) z ≃ₗ[ℂ] eigenspace (T N L β).toLinearMap z :=
  LinearEquiv.ofBijective _ (eigMap_bijective N L β hz)

theorem finite_eigenspace (N L : ℕ+) (β : ℝ) (hz : z ≠ 0) :
    Module.Finite ℂ (eigenspace (B N L β) z) := by
  have := ContinuousLinearMap.finite_dimensional_eigenspace (compact_T N L β) z hz
  exact Module.Finite.equiv (eigEquiv N L β hz).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
