module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Definition
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic

/-! A reflection reversing a real orthogonal transformation can be
chosen to fix a prescribed vector. We construct the fixed subspace
by making all powers symmetric on it and extending it maximally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E ≃ₗᵢ[ℝ] E} {S : Submodule ℝ E} {x y : E}

def Pairs (u : E ≃ₗᵢ[ℝ] E) (x y : E) : Prop :=
  ∀ n : ℤ, ⟪(u ^ n) x, y⟫_ℝ = ⟪x, (u ^ n) y⟫_ℝ

theorem Pairs.refl (u : E ≃ₗᵢ[ℝ] E) (x : E) : Pairs u x x :=
  fun _ => real_inner_comm _ _

theorem Pairs.symm (h : Pairs u x y) : Pairs u y x := by
  intro n
  rw [real_inner_comm, real_inner_comm ((u ^ n) x) y, h n]

theorem Pairs.add_smul {z w : E} (h : Pairs u x y) (h' : Pairs u x w)
    (h'' : Pairs u z y) (h''' : Pairs u z w) (a b : ℝ) :
    Pairs u (x + a • z) (y + b • w) := by
  intro n
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h n, h' n, h'' n, h''' n]

def SymmetricOn (u : E ≃ₗᵢ[ℝ] E) (S : Submodule ℝ E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Pairs u x y

theorem symmetric_line (u : E ≃ₗᵢ[ℝ] E) (v : E) : SymmetricOn u (ℝ ∙ v) := by
  intro x hx y hy n
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, Pairs.refl u v n]

theorem SymmetricOn.extend (h : SymmetricOn u S) (hz : ∀ y ∈ S, Pairs u x y) :
    SymmetricOn u (S ⊔ ℝ ∙ x) := by
  intro v hvi w hwi
  obtain ⟨v,hv,z,hz',rfl⟩ := Submodule.mem_sup.mp hvi
  obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp hwi
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz'
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp ht
  exact (h v hv w hw).add_smul (hz v hv).symm (hz w hw) (Pairs.refl _ _) _ _

def Complete (u : E ≃ₗᵢ[ℝ] E) (S : Submodule ℝ E) : Prop :=
  ∀ x, x ∈ S ↔ ∀ y ∈ S, Pairs u x y

theorem complete_exists [FiniteDimensional ℝ E] (u : E ≃ₗᵢ[ℝ] E) (v : E) :
    ∃ S : Submodule ℝ E, v ∈ S ∧ Complete u S := by
  let D := {S : Submodule ℝ E | v ∈ S ∧ SymmetricOn u S}
  have hn : D.Nonempty :=
    ⟨ℝ ∙ v, Submodule.mem_span_singleton_self _, symmetric_line u v⟩
  obtain ⟨S,⟨hs,he⟩,hmax⟩ := WellFoundedGT.exists_maximal inferInstance D hn
  refine ⟨S,hs,fun x => ⟨he x,fun hx => ?_⟩⟩
  have hz : S ⊔ ℝ ∙ x ≤ S := hmax ⟨Submodule.mem_sup_left hs, he.extend hx⟩ le_sup_left
  exact hz (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
