module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.FieldTheory.PrimitiveElement

/-! A family of distinct roots of the primitive equation gives distinct
maps on the entire finite algebra. Integrality ensures that the
fraction-field embeddings take values in the target ring. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open Polynomial Module

variable {S B G κ : Type} [CommRing S] [CommRing B] [Algebra S B] [Module.Finite S B]
    [CommRing G] [IsDomain G] [IsIntegrallyClosed G]

omit [IsDomain G] in
theorem restrict_integral (v : S →+* G) (f : B →+* FractionRing G)
    (hc : ∀ s, f (algebraMap S B s) = algebraMap G (FractionRing G) (v s)) :
    ∃ A : B →+* G, (∀ x, algebraMap G (FractionRing G) (A x) = f x) ∧
      ∀ s, A (algebraMap S B s) = v s := by
  let j := algebraMap G (FractionRing G)
  have hj := IsFractionRing.injective G (FractionRing G)
  have he : f.comp (algebraMap S B) = j.comp v := RingHom.ext hc
  have hl (x : B) : ∃ y, j y = f x := by
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    obtain ⟨p,hp,hx⟩ := Algebra.IsIntegral.isIntegral (R := S) x
    refine ⟨p.map v,hp.map _,?_⟩
    change (p.map v).eval₂ j (f x) = 0
    rw [eval₂_map,← he,← hom_eval₂,hx,map_zero]
  choose a ha using hl
  refine ⟨{ toFun := a
            map_one' := hj ((ha _).trans (by rw [map_one,map_one]))
            map_mul' := fun x y => hj ((ha _).trans (by
              change f (x*y) = j (a x * a y)
              rw [map_mul,map_mul,ha,ha]))
            map_zero' := hj ((ha _).trans (by rw [map_zero,map_zero]))
            map_add' := fun x y => hj ((ha _).trans (by
              change f (x+y) = j (a x + a y)
              rw [map_add,map_add,ha,ha])) },ha,?_⟩
  exact fun s => hj ((ha _).trans (hc s))

attribute [local instance] FractionRing.liftAlgebra

variable [IsDomain S] [IsDomain B] [IsTorsionFree S B]

theorem embeddings
    (b : PowerBasis (FractionRing S) (FractionRing B)) (p : Polynomial S)
    (hp : p.map (algebraMap S (FractionRing S)) = minpoly (FractionRing S) b.gen)
    (v : S →+* G) (hv : Function.Injective v)
    (z : κ → G) (hz : Function.Injective z) (hr : ∀ i, p.eval₂ v (z i) = 0) :
    ∃ A : κ → B →+* G, Function.Injective A ∧ ∀ i s, A i (algebraMap S B s) = v s := by
  let K := FractionRing S
  let L := FractionRing B
  let Ω := FractionRing G
  let j := algebraMap G Ω
  have hj := IsFractionRing.injective G Ω
  let u : K →+* Ω := IsFractionRing.lift (g := j.comp v) (hj.comp hv)
  let : Algebra K Ω := u.toAlgebra
  have hu (s : S) : algebraMap K Ω (algebraMap S K s) = j (v s) :=
    IsFractionRing.lift_algebraMap (g := j.comp v) (hj.comp hv) s
  have he : (algebraMap K Ω).comp (algebraMap S K) = j.comp v := RingHom.ext hu
  have hq (i) : aeval (j (z i)) (minpoly K b.gen) = 0 := by
    rw [← hp,aeval_def,eval₂_map,he,← hom_eval₂,hr,map_zero]
  let φ (i) : L →ₐ[K] Ω := b.lift _ (hq i)
  let f (i) : B →+* Ω := (φ i).toRingHom.comp (algebraMap B L)
  have hc (i s) : f i (algebraMap S B s) = j (v s) := by
    change φ i (algebraMap B L (algebraMap S B s)) = _
    rw [← IsScalarTower.algebraMap_apply S B L,IsScalarTower.algebraMap_apply S K L,
      AlgHom.commutes,hu]
  choose A hA hA' using fun i => restrict_integral v (f i) (hc i)
  refine ⟨A,?_,hA'⟩
  intro i k hik
  have hφ : (φ i).toRingHom = (φ k).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := B)
    intro x
    change f i x = f k x
    rw [← hA,← hA,hik]
  apply hz
  apply hj
  have h : φ i b.gen = φ k b.gen := DFunLike.congr_fun hφ b.gen
  simpa only [φ,PowerBasis.lift_gen] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
