module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Curve
public import UniqueCFT.Analysis.Rigidity.Arc.Residue

/-! For a class with prime annihilator, retain a whole cyclic module
under passage to the affine ratio chart. Localizing away from that prime
ensures that every surviving multiple has the same order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open IsLocalRing UniqueCFT.Rigidity.Arc

variable {R ι : Type} [CommRing R] {F : ι → R} {x s : R}

/-- Multiplying the denominator by a scalar also scales all the terms
in the power of the enlarged ideal. -/
theorem dependent_multiple {d : ℕ}
    (hd : s * x^(d+1) ∈ Ideal.span (Set.range F) *
      (Ideal.span (Set.range F) ⊔ Ideal.span {x})^d) :
    Dependent F (s*x) := by
  let I := Ideal.span (Set.range F)
  have he : Ideal.span {s} * (I ⊔ Ideal.span {x}) ≤ I ⊔ Ideal.span {s*x} := by
    rw [Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton]
    exact sup_le_sup Ideal.mul_le_right le_rfl
  have hs : s ∈ Ideal.span {s} := Ideal.subset_span (Set.mem_singleton _)
  have hm := Ideal.mul_mem_mul (Ideal.pow_mem_pow hs d) hd
  rw [mul_left_comm (Ideal.span {s} ^ d),← mul_pow,← mul_assoc,← pow_succ,← mul_pow] at hm
  exact ⟨d,Ideal.mul_mono le_rfl (Ideal.pow_right_mono he _) hm⟩


theorem dependent_of_center {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    (hx : x ≠ 0) (hs : algebraMap R (Chart.domain K F x) s ∈ Chart.center K F x) :
    Dependent F (s*x) := by
  have hi := IsFractionRing.injective R K
  have hz := (map_ne_zero_iff _ hi).mpr hx
  let J := Ideal.span (Set.range F) ⊔ Ideal.span {x}
  have hm : x ∈ J := le_sup_right (a := Ideal.span (Set.range F))
    (Ideal.subset_span (Set.mem_singleton _))
  have hg (i : ι) : F i ∈ J := le_sup_left (b := Ideal.span {x})
    (Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨d,z,hz',he⟩ := Chart.center_numerator hz hm hg hs
  have he' : s * x^(d+1) = z := hi (by rw [map_mul,map_pow]; exact he)
  exact dependent_multiple (d := d) (he'.symm ▸ hz')

variable [IsDomain R] [IsNoetherianRing R] [Finite ι]

theorem separating_curve {P : Ideal R} (hp : P.IsPrime)
    (hx : x ≠ 0) (ha : ∀ s, Dependent F (s*x) → s ∈ P) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (φ : R →+* B), φ x ≠ 0 ∧ (∀ s, s ∉ P → IsUnit (φ s)) ∧
      Smaller (φ ∘ F) (φ x) := by
  let K := FractionRing R
  let D := Chart.domain K F x
  let u := algebraMap R D
  have hi := IsFractionRing.injective R K
  have hz := (map_ne_zero_iff _ hi).mpr hx
  have hu : Function.Injective u := fun _ _ e => hi (congrArg (fun z : D => (z : K)) e)
  have hdis : Disjoint (Chart.center K F x : Set D) (P.primeCompl.map u : Set D) := by
    apply Set.disjoint_left.mpr
    rintro _ he ⟨s,hs,rfl⟩
    exact hs (ha s (dependent_of_center hx he))
  obtain ⟨Q,hQ,hle,hQ'⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
  let W := Localization.AtPrime Q
  let v := algebraMap D W
  have : IsNoetherianRing D := Chart.noetherian
  have : IsDomain W := IsLocalization.isDomain_of_atPrime W Q
  have : IsNoetherianRing W := IsLocalization.isNoetherianRing Q.primeCompl W
    (Chart.noetherian (K := K))
  have hv : Function.Injective v := IsLocalization.injective W Q.primeCompl_le_nonZeroDivisors
  obtain ⟨B,b,hB,hD,w,hw,hw'⟩ := local_curve (v (u x))
    ((map_ne_zero_iff _ hv).mpr ((map_ne_zero_iff _ hu).mpr hx))
  refine ⟨B,b,hB,hD,w.comp (v.comp u),hw',?_,?_⟩
  · intro s hs
    have hne : u s ∉ Q := fun h => Set.disjoint_left.mp hQ' h ⟨s,hs,rfl⟩
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff W Q (u s)).mpr hne).map w
  intro i
  have hm : v (Chart.coord K F x i) ∈ maximalIdeal W :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff W Q _).mpr
      (hle (Ideal.subset_span (Set.mem_range_self i)))
  refine ⟨_,map_nonunit w _ hm,?_⟩
  change w (v (algebraMap R D (F i))) = w (v (u x)) * _
  rw [Chart.coordinate_eq hz,map_mul,map_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
