module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection
public import Mathlib.RingTheory.Ideal.GoingUp

/-! Locality, faithfulness and descent of the sum for the parameter
sheets. Every sheet is faithful on its own branch since the finite
projection is injective on the base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization

open IsLocalRing MvPowerSeries Module
open Selection.Projection (Formal)

variable {S B G ι β γ κ : Type}

theorem sheet_injective [CommRing S] [Nontrivial S] [CommRing B] [IsDomain B]
    [Algebra S B] [Module.Finite S B] [CommRing G] (v : S →+* G)
    (hv : Function.Injective v) (f : B →+* G) (hc : ∀ s, f (algebraMap S B s) = v s) :
    Function.Injective f := by
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply Ideal.eq_bot_of_under_eq_bot (R := S)
  ext x
  change f (algebraMap S B x) = 0 ↔ x ∈ (⊥ : Ideal S)
  rw [hc,map_eq_zero_iff _ hv,Ideal.mem_bot]

theorem local_formal (f : Formal ι →ₐ[ℂ] Formal γ) : IsLocalHom f := by
  let u := constantCoeff.comp f.toRingHom
  have hu : Function.Surjective u := by
    intro c
    refine ⟨algebraMap ℂ (Formal ι) c,?_⟩
    change constantCoeff (f (algebraMap ℂ (Formal ι) c)) = c
    rw [f.commutes]
    exact constantCoeff_C c
  have he : RingHom.ker u = maximalIdeal (Formal ι) :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective u hu)
  constructor
  intro x hx
  by_contra hn
  have hz : u x = 0 := show x ∈ RingHom.ker u from he.symm ▸
    (show x ∈ maximalIdeal (Formal ι) from hn)
  exact (hx.map constantCoeff).ne_zero hz

attribute [local instance] FractionRing.liftAlgebra

variable [Fintype β] [Fintype κ] [CommRing B] [IsDomain B]
    [Algebra (Formal β) B] [IsTorsionFree (Formal β) B] [Module.Finite (Formal β) B]

theorem trace (v : Formal β →+* Formal γ) (hv : Function.Injective v)
    (A : κ → B →+* Formal γ) (hd : Function.Injective A)
    (hc : ∀ k x, A k (algebraMap (Formal β) B x) = v x)
    (hn : Fintype.card κ = finrank (Formal β) B) (x : B) :
    ∃ p, v p = ∑ k, A k x := by
  have : IsDomain (Formal β) := NoZeroDivisors.to_isDomain _
  have : IsDomain (Formal γ) := NoZeroDivisors.to_isDomain _
  have : CharZero (Formal β) := charZero_of_injective_ringHom
    (C (σ := β) (R := ℂ)).injective
  have := integrally_closed β
  apply total_lands v hv A (fun k => sheet_injective v hv (A k) (hc k)) hd hc _ x
  exact hn.trans (IsFractionRing.finrank_eq _ _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization
end
