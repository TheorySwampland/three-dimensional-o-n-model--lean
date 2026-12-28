module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

/-! Finite detection for one ideal. In a prime cyclic factor, a test
which separates every nonzero multiple of one class separates the
entire remaining submodule. Ascending chain induction then chooses
only finitely many tests. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

private theorem prime_step (J : Ideal R) (hJ : J ≠ ⊤) :
    ∃ z : R, z ∉ J ∧ (J.colon {z}).IsPrime := by
  have := Submodule.Quotient.nontrivial_iff.mpr hJ
  obtain ⟨P,hP⟩ := associatedPrimes.nonempty R (R ⧸ J)
  obtain ⟨hp,x,rfl⟩ := isAssociatedPrime_iff.mp hP
  obtain ⟨z,rfl⟩ := J.mkQ_surjective x
  have he : (⊥ : Submodule R (R ⧸ J)).colon {J.mkQ z} = J.colon {z} := by
    ext r
    rw [Submodule.mem_colon_singleton,Submodule.mem_colon_singleton,
      ← map_smul,Submodule.mem_bot,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rw [he] at hp
  refine ⟨z,fun hz => hp.ne_top ?_,hp⟩
  exact top_unique fun r _ => Submodule.mem_colon_singleton.mpr (J.mul_mem_left r hz)

omit [IsNoetherianRing R] in
private theorem coefficient {J : Ideal R} {z y : R} (hy : y ∈ J ⊔ Ideal.span {z}) :
    ∃ a : R, y - a*z ∈ J := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
  exact ⟨a,by rwa [mul_comm a,add_sub_cancel_right]⟩

/-- The hypotheses are required for prime annihilators only. No descending
chain condition on the collection of tests is needed. -/
theorem finite_of_prime_colon {T : Type*} {I : Ideal R} {K : T → Ideal R}
    (hK : ∀ t, I ≤ K t)
    (hsep : ∀ x : R, (I.colon {x}).IsPrime → ∃ t, ∀ a, a*x ∈ K t → a*x ∈ I) :
    ∃ s : Finset T, ∀ x, (∀ t ∈ s, x ∈ K t) → x ∈ I := by
  classical
  let P (J : Ideal R) := I ≤ J ∧
    ∃ s : Finset T, ∀ x ∈ J, (∀ t ∈ s, x ∈ K t) → x ∈ I
  suffices h : P ⊤ by
    obtain ⟨s,hs⟩ := h.2
    exact ⟨s,fun x => hs x Submodule.mem_top⟩
  refine WellFoundedGT.induction_top (P := P) ⟨I,le_rfl,∅,fun _ hx _ => hx⟩ ?_
  rintro J hJ ⟨hi,s,hs⟩
  obtain ⟨z,hz,hp⟩ := prime_step J hJ
  let L := J ⊔ Ideal.span {z}
  have hj : J < L := lt_of_le_of_ne le_sup_left fun h =>
    hz ((show L ≤ J from h.symm.le) ((show Ideal.span {z} ≤ L from le_sup_right) (Ideal.subset_span (Set.mem_singleton z))))
  refine ⟨L,hj,hi.trans hj.le,?_⟩
  by_cases hdone : ∀ x ∈ L, (∀ t ∈ s, x ∈ K t) → x ∈ I
  · exact ⟨s,hdone⟩
  push Not at hdone
  obtain ⟨x,hx,hxs,hxi⟩ := hdone
  obtain ⟨a,ha⟩ := coefficient hx
  have hna : a ∉ J.colon {z} := fun h => hxi (hs x
    (sub_add_cancel x (a*z) ▸ J.add_mem ha (Submodule.mem_colon_singleton.mp h)) hxs)
  have he : I.colon {x} = J.colon {z} := by
    ext r
    rw [Submodule.mem_colon_singleton]
    change r*x ∈ I ↔ _
    constructor
    · intro hr
      have hu := J.sub_mem (hi hr) (J.mul_mem_left r ha)
      rw [mul_sub,sub_sub_cancel,← mul_assoc] at hu
      exact (hp.mem_or_mem (show r*a ∈ J.colon {z} from
        Submodule.mem_colon_singleton.mpr hu)).resolve_right hna
    · intro hr
      have h₁ : (r*a)*z ∈ J :=
        Submodule.mem_colon_singleton.mp ((J.colon {z}).mul_mem_right a hr)
      have h₂ := J.add_mem (J.mul_mem_left r ha) h₁
      rw [mul_sub,mul_assoc,sub_add_cancel] at h₂
      exact hs _ h₂ fun t ht => (K t).mul_mem_left r (hxs t ht)
  obtain ⟨t,ht⟩ := hsep x (by rwa [he])
  refine ⟨insert t s,?_⟩
  intro y hy hys
  obtain ⟨b,hb⟩ := coefficient hy
  have hdiff : b*x-a*y ∈ J := by
    have hu := J.sub_mem (J.mul_mem_left b ha) (J.mul_mem_left a hb)
    rwa [show b*(x-a*z)-a*(y-b*z) = b*x-a*y by ring] at hu
  have hm (u : T) (hu : u ∈ s) := hys u (Finset.mem_insert_of_mem hu)
  have hi' := hs _ hdiff fun u hu =>
    (K u).sub_mem ((K u).mul_mem_left b (hxs u hu)) ((K u).mul_mem_left a (hm u hu))
  have hb' : b*x ∈ K t := by
    have hu := (K t).add_mem (hK t hi') ((K t).mul_mem_left a (hys t (Finset.mem_insert_self _ _)))
    rwa [sub_add_cancel] at hu
  have hz' : b ∈ J.colon {z} := he ▸ (show b ∈ I.colon {x} from
    Submodule.mem_colon_singleton.mpr (ht b hb'))
  have hy' := J.add_mem hb (Submodule.mem_colon_singleton.mp hz')
  rw [smul_eq_mul,sub_add_cancel] at hy'
  exact hs _ hy' hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
