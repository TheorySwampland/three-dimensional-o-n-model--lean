module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Direct

/-! The star algebra of all finite tests in the joint and independent representations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}

open UniqueCFT.Entropy.PulseWord.Algebra

variable {a b c d : H →L[ℂ] H}

def tag (a b : H →L[ℂ] H) : Carrier H →L[ℂ] Carrier H := block (a*b) (rep a b)

omit [CompleteSpace H] in
theorem tag_scalar (z : ℂ) :
    tag (z • (1 : H →L[ℂ] H)) 1 = algebraMap ℂ _ z := by
  rw [Algebra.algebraMap_eq_smul_one]
  have h : rep (z • (1 : H →L[ℂ] H)) 1 = z • (1 : Product H →L[ℂ] Product H) := by
    apply ext_rep
    intro x y
    rw [rep_pair,smul_apply,one_apply_eq_self,one_apply_eq_self,smul_apply,one_apply_eq_self,
      ← first_apply, map_smul,first_apply]
  rw [tag,h,mul_one]
  rfl

theorem tag_star (h : Apart A B) (ha : a ∈ A) (hb : b ∈ B) :
    star (tag a b) = tag (star a) (star b) := by
  have he := VonNeumannAlgebra.mem_commutant_iff.mp (h (star_mem ha)) _ (star_mem hb)
  rw [tag,block_star,star_mul,rep_star,he]
  rfl

theorem tag_mul (h : Apart A B) (hc : c ∈ A) (hb : b ∈ B) (a d : H →L[ℂ] H) :
    tag a b * tag c d = tag (a*c) (b*d) := by
  have he := VonNeumannAlgebra.mem_commutant_iff.mp (h hc) _ hb
  rw [tag,tag,tag,block_mul,rep_mul,mul_assoc,← mul_assoc b,he,mul_assoc,mul_assoc]

def family (h : Apart A B) : StarSubalgebra ℂ (Carrier H →L[ℂ] Carrier H) where
  carrier := {T | ∃ (ι : Type) (_ : Fintype ι) (u v : ι → H →L[ℂ] H),
    (∀ i, u i ∈ A) ∧ (∀ i, v i ∈ B) ∧ T = ∑ i, tag (u i) (v i)}
  algebraMap_mem' z := by
    refine ⟨Unit,inferInstance,fun _ => z • (1 : H →L[ℂ] H),fun _ => 1,
      fun _ => A.toStarSubalgebra.smul_mem (one_mem _) _,fun _ => one_mem B,?_⟩
    rw [Fintype.sum_unique,tag_scalar]
  add_mem' := by
    rintro _ _ ⟨ι,hι,u,v,hu,hv,rfl⟩ ⟨κ,hκ,w,z,hw,hz,rfl⟩
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim u w,Sum.elim v z,?_,?_,?_⟩
    · exact fun i => by cases i with | inl i => exact hu i | inr j => exact hw j
    · exact fun i => by cases i with | inl i => exact hv i | inr j => exact hz j
    · rw [Fintype.sum_sum_type]
      rfl
  mul_mem' := by
    rintro _ _ ⟨ι,hι,u,v,hu,hv,rfl⟩ ⟨κ,hκ,w,z,hw,hz,rfl⟩
    refine ⟨ι × κ,inferInstance,fun p => u p.1 * w p.2,fun p => v p.1 * z p.2,
      fun p => mul_mem (hu _) (hw _),fun p => mul_mem (hv _) (hz _),?_⟩
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => tag_mul h (hw j) (hv i) _ _
  star_mem' := by
    rintro _ ⟨ι,hι,u,v,hu,hv,rfl⟩
    refine ⟨ι,hι,fun i => star (u i),fun i => star (v i),
      fun i => star_mem (hu i),fun i => star_mem (hv i),?_⟩
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => tag_star h (hu i) (hv i)

theorem tag_mem (h : Apart A B) (ha : a ∈ A) (hb : b ∈ B) : tag a b ∈ family h := by
  refine ⟨Unit,inferInstance,fun _ => a,fun _ => b,fun _ => ha,fun _ => hb,?_⟩
  rw [Fintype.sum_unique]

def opposite (h : Apart A B) : VonNeumannAlgebra (Carrier H) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (family h : Set _)
  centralizer_centralizer' := by simp

def coupled (h : Apart A B) := (opposite h).commutant

theorem mem_coupled (h : Apart A B) (ha : a ∈ A) (hb : b ∈ B) : tag a b ∈ coupled h := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro X hX
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hX _ (tag_mem h ha hb)).1.symm

theorem coupled_set (h : Apart A B) :
    (coupled h : Set (Carrier H →L[ℂ] Carrier H)) =
      (family h : Set (Carrier H →L[ℂ] Carrier H)).centralizer.centralizer := by
  simp [coupled,opposite]

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
