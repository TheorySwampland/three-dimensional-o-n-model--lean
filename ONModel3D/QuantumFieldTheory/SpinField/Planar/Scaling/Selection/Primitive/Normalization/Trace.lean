module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! For a finite domain over a normal base, a full family of distinct
sheets has its sum in the base. Count the embeddings after passage to
the fraction fields and use integrality of the field trace. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization

open Module

variable {S B G κ : Type} [CommRing S] [IsDomain S] [CharZero S] [IsIntegrallyClosed S]
    [CommRing B] [IsDomain B] [Algebra S B] [IsTorsionFree S B] [Module.Finite S B]
    [CommRing G] [IsDomain G] [Fintype κ]

attribute [local instance] FractionRing.liftAlgebra

theorem total_lands (v : S →+* G) (hv : Function.Injective v)
    (A : κ → B →+* G) (ha : ∀ i, Function.Injective (A i)) (hd : Function.Injective A)
    (hc : ∀ i x, A i (algebraMap S B x) = v x)
    (hn : Fintype.card κ = finrank (FractionRing S) (FractionRing B)) (x : B) :
    ∃ p : S, v p = ∑ i, A i x := by
  let K := FractionRing S
  let L := FractionRing B
  let Ω := AlgebraicClosure (FractionRing G)
  have : CharZero K := charZero_of_injective_ringHom (IsFractionRing.injective S K)
  let e := (algebraMap (FractionRing G) Ω).comp (algebraMap G (FractionRing G))
  have he : Function.Injective e :=
    (algebraMap (FractionRing G) Ω).injective.comp (IsFractionRing.injective G _)
  let u : K →+* Ω := IsFractionRing.lift (g := e.comp v) (he.comp hv)
  let : Algebra K Ω := u.toAlgebra
  have hu (s : S) : algebraMap K Ω (algebraMap S K s) = e (v s) :=
    IsFractionRing.lift_algebraMap (g := e.comp v) (he.comp hv) s
  have hφ (i : κ) : ∃ φ : L →ₐ[K] Ω, ∀ y, φ (algebraMap B L y) = e (A i y) := by
    let f : L →+* Ω := IsFractionRing.lift (g := e.comp (A i)) (he.comp (ha i))
    have hf (y : B) : f (algebraMap B L y) = e (A i y) :=
      IsFractionRing.lift_algebraMap (g := e.comp (A i)) (he.comp (ha i)) y
    have h : f.comp (algebraMap K L) = algebraMap K Ω := by
      apply IsFractionRing.ringHom_ext (A := S)
      intro s
      rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply S K L,
        IsScalarTower.algebraMap_apply S B L,hf,hc,hu]
    exact ⟨{ f with commutes' := fun a => DFunLike.congr_fun h a },hf⟩
  choose φ hφ' using hφ
  have hi : Function.Injective φ := by
    intro i j hij
    apply hd
    ext y
    apply he
    rw [← hφ',← hφ',hij]
  have hb := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hi,hn.trans (AlgHom.card K L Ω).symm⟩
  have hx : IsIntegral S (algebraMap B L x) :=
    (Algebra.IsIntegral.isIntegral (R := S) x).map (IsScalarTower.toAlgHom S B L)
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (Algebra.isIntegral_trace (L := K) hx)
  refine ⟨p,he ?_⟩
  rw [← hu,hp,trace_eq_sum_embeddings,map_sum]
  symm
  exact Fintype.sum_equiv (Equiv.ofBijective φ hb) _ _ fun i => (hφ' i x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization
