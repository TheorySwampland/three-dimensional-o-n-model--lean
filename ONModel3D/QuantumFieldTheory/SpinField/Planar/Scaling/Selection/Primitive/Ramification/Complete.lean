module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Embedding

/-! Formal splitting above a finite projection. The normalized ring is
not assumed to have a basis over the projection. Only its generic rank
enters the count of distinct conjugates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open MvPowerSeries Module Selection.Projection Selection.Normalization
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β : Type}

def FormalSheets (P : Ideal (Formal ι)) [Fintype β] (u : Formal β →ₐ[ℂ] Formal ι) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (m : β → β →₀ ℕ) (h0 : ∀ i, m i ≠ 0)
    (A : κ → (Formal ι ⧸ P) →ₐ[ℂ] Formal β),
    Function.Injective (exponent m) ∧ Function.Injective A ∧
    Fintype.card κ = degree P u ∧
    ∀ k x, A k (restriction P u x) = monomialTarget m h0 x

attribute [local instance] FractionRing.liftAlgebra

variable [Fintype ι] (P : Ideal (Formal ι)) [P.IsPrime]

theorem complete_sheets :
    ∃ (γ : Type) (_ : Fintype γ) (u : Formal γ →ₐ[ℂ] Formal ι),
      FiniteBase P u ∧ FormalSheets P u := by
  classical
  obtain ⟨β,_,u,hf⟩ := exists_finite_base P
  let S := Formal β
  let B := Formal ι ⧸ P
  let K := FractionRing S
  let L := FractionRing B
  have : IsDomain S := NoZeroDivisors.to_isDomain _
  have : CharZero S := charZero_of_injective_ringHom (C (σ := β) (R := ℂ)).injective
  have : CharZero K := charZero_of_injective_ringHom (IsFractionRing.injective S K)
  have := integrally_closed β
  let _ := (restriction P u).toAlgebra
  have : Module.Finite S B := hf.2.2
  have : IsTorsionFree S B := Module.isTorsionFree_iff_algebraMap_injective.mpr hf.2.1
  obtain ⟨b,p,hp,hb,hs,hd⟩ := primitive_equation S K L
  obtain ⟨γ,_,e,m,h0,z,he,hi,hz,hr⟩ := chart p hp hs
  let G := Formal γ
  have : IsDomain G := NoZeroDivisors.to_isDomain _
  have := integrally_closed γ
  let v := (monomialTarget m h0).comp e.toAlgHom
  have hv : Function.Injective v.toRingHom := (target_injective h0 hi).comp e.injective
  obtain ⟨A,hA,hc⟩ := embeddings b p hb v.toRingHom hv z hz hr
  have hconst (i) (c : ℂ) : A i (algebraMap ℂ B c) = algebraMap ℂ G c := by
    have h : algebraMap S B (algebraMap ℂ S c) = algebraMap ℂ B c := by
      change Ideal.Quotient.mk P (u (algebraMap ℂ S c)) = _
      rw [u.commutes]
      rfl
    rw [← h,hc]
    exact v.commutes c
  let a (i) : B →ₐ[ℂ] G := { A i with commutes' := hconst i }
  refine ⟨γ,inferInstance,u.comp e.symm.toAlgHom,base_change hf e.symm he,
    Fin p.natDegree,inferInstance,m,h0,a,hi,?_,?_,?_⟩
  · intro i j hij
    exact hA (RingHom.ext fun x => DFunLike.congr_fun hij x)
  · rw [Fintype.card_fin,hd,degree_change]
    exact IsFractionRing.finrank_eq S K B L
  intro i x
  change A i (algebraMap S B (e.symm x)) = _
  rw [hc]
  change monomialTarget m h0 (e (e.symm x)) = _
  rw [AlgEquiv.apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
end
