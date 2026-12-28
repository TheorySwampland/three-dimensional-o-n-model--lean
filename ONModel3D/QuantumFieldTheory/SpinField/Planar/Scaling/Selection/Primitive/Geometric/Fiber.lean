module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Congruence
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A single element separates a minimal prime from all other
components. Over fixed base values a finite algebra has finitely many
series-valued points, and a finite jet separates one from the rest. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric

open Selection.Terminal

variable {R S : Type} [CommRing R] [CommRing S]

theorem separator [IsNoetherianRing R] {I P : Ideal R} (hP : P ∈ I.minimalPrimes) :
    ∃ D ∉ P, ∀ x ∈ P, x * D ∈ I.radical := by
  have hx : P ∈ (I.radical.colon ({1} : Set R)).minimalPrimes := by
    have h : I.radical.colon ({1} : Set R) = I.radical := by
      ext x
      rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_one]
    rw [h,Ideal.radical_minimalPrimes]
    exact hP
  obtain ⟨D,hD⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes hx
  have hh (x) : x ∈ P ↔ x*D ∈ I.radical := by
    rw [hD,Submodule.mem_colon_singleton,smul_eq_mul]
  refine ⟨D,?_,fun x => (hh x).mp⟩
  intro h
  have hz : D^2 ∈ I.radical := by rw [pow_two]; exact (hh D).mp h
  apply hP.isPrime.one_notMem
  rw [hh,one_mul]
  exact Ideal.mem_radical_of_pow_mem hz

theorem finite_fiber (P : Ideal R) (u : S →+* R) (hf : ((Ideal.Quotient.mk P).comp u).Finite)
    (v : S →+* Series) :
    {b : R →+* Series | P ≤ RingHom.ker b ∧ b.comp u = v}.Finite := by
  let K := FractionRing Series
  let j := algebraMap Series K
  let _ := ((Ideal.Quotient.mk P).comp u).toAlgebra
  let _ := (j.comp v).toAlgebra
  have : Module.Finite S (R ⧸ P) := hf
  let T := {b : R →+* Series | P ≤ RingHom.ker b ∧ b.comp u = v}
  let f (b : T) : (R ⧸ P) →ₐ[S] K :=
    { j.comp (Ideal.Quotient.lift P b.val b.property.1) with
      commutes' := fun s => congrArg j (DFunLike.congr_fun b.property.2 s) }
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply RingHom.ext
    intro x
    apply IsFractionRing.injective Series K
    exact DFunLike.congr_fun h (Ideal.Quotient.mk P x)
  exact Finite.of_injective f hi

theorem separate_jet {s : Set (R →+* Series)} (hs : s.Finite) (a : R →+* Series) :
    ∃ n : ℕ, ∀ b ∈ s, (∀ x, PowerSeries.X^n ∣ b x - a x) → b = a := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert b s _ _ ih =>
    obtain ⟨m,hm⟩ := ih
    by_cases hb : b = a
    · exact ⟨m,fun y h hy => (Set.mem_insert_iff.mp h).elim
        (fun h' => h'.trans hb) (fun h' => hm y h' hy)⟩
    have hn : ∃ x k, PowerSeries.coeff k (b x - a x) ≠ 0 := by
      by_contra! h
      exact hb (RingHom.ext fun x => sub_eq_zero.mp
        (PowerSeries.ext fun k => (h x k).trans (map_zero _).symm))
    obtain ⟨x,k,hk⟩ := hn
    refine ⟨max (k+1) m,fun y hy h => ?_⟩
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact False.elim (hk (PowerSeries.X_pow_dvd_iff.mp (h x) k
        ((Nat.lt_succ_self k).trans_le (le_max_left _ _))))
    exact hm y hy fun z => (pow_dvd_pow _ (le_max_right _ _)).trans (h z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric
