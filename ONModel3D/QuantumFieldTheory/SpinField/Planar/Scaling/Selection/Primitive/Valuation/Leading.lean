module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Polynomial

/-! At a new order the transverse test becomes linear on series which
satisfy every lower-order test. This holds even when some of the jets
at those lower orders cannot be prolonged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open MvPolynomial

variable {ι I : Type} [Fintype ι] {n : ℕ} {F : ι → MvPowerSeries ι ℂ}

theorem radical_iff_field {R : Type} [CommRing R] {J : Ideal R} {q : R} :
    q ∈ J.radical ↔ ∀ (K : Type) [Field K] (u : R →+* K), J ≤ RingHom.ker u → u q = 0 := by
  constructor
  · intro h K _ u hu
    exact ((Ideal.radical_mono hu).trans_eq (RingHom.ker_isPrime u).radical) h
  intro h
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro P ⟨hp,hprime⟩
  let K := FractionRing (R ⧸ P)
  let u := (algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P)
  have hu (x) : u x = 0 ↔ x ∈ P := by
    rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  exact (hu _).mp (h K u fun x hx => (hu _).mpr (hp hx))

variable {K : Type} [Field K]

theorem test_radical_iff {q : Direction ι n} :
    q ∈ (equations F n).radical ↔
      ∀ (K : Type) [Field K] [CharZero K] (ρ : MvPowerSeries ι ℂ →+* K)
        (v : ι → PowerSeries K), (∀ i, ∀ j ≤ n, PowerSeries.coeff j (expand ρ v (F i)) = 0) →
        eval₂Hom ρ (fun p : ι × Fin n => PowerSeries.coeff p.2.val (v p.1)) q = 0 := by
  rw [radical_iff_field]
  constructor
  · intro h K _ _ ρ v hf
    let u := eval₂Hom ρ (fun p : ι × Fin n => PowerSeries.coeff p.2.val (v p.1))
    have hv (i : ι) (k : ℕ) (hk : k < n) :
        u (velocity n i k) = PowerSeries.coeff k (v i) := by
      rw [velocity,dite_eq_left hk,show u = eval₂Hom ρ _ from rfl,eval₂Hom_X']
    apply h K u
    apply Ideal.span_le.mpr
    rintro _ ⟨i,m,hm,rfl⟩
    exact (specialize u ρ v (eval₂Hom_C _ _) hv hm _).trans (hf i m hm)
  intro h K _ u hu
  let ρ := u.comp C
  have : CharZero K := charZero_of_injective_ringHom
    (ρ.comp (MvPowerSeries.C (R := ℂ))).injective
  let v (i : ι) := PowerSeries.mk fun j => u (velocity n i j)
  have hv (i : ι) (k : ℕ) (_ : k < n) : u (velocity n i k) = PowerSeries.coeff k (v i) :=
    (PowerSeries.coeff_mk k (fun j => u (velocity n i j))).symm
  have he : eval₂Hom ρ (fun p : ι × Fin n => PowerSeries.coeff p.2.val (v p.1)) = u := by
    ext a
    · exact eval₂Hom_C _ _ _
    rw [eval₂Hom_X',← hv _ _ a.2.isLt,velocity,dite_eq_left a.2.isLt]
  rw [← he]
  apply h K ρ v
  intro i j hj
  rw [← specialize u ρ v (fun _ => rfl) hv hj]
  exact hu (Ideal.subset_span ⟨i,j,hj,rfl⟩)

private theorem leading (p q : PowerSeries K) (h : ∀ j < n, PowerSeries.coeff j q = 0) :
    PowerSeries.coeff n (p*q) = PowerSeries.constantCoeff p * PowerSeries.coeff n q := by
  rw [PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (0,n) (by simp)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rintro ⟨i,j⟩ hij hne
  have he : i+j=n := Finset.mem_antidiagonal.mp hij
  have hj : j<n := by
    by_contra hn
    exact hne (Prod.ext (show i=0 by omega) (show j=n by omega))
  rw [h j hj,mul_zero]

variable [Fintype I] {g : I → MvPowerSeries ι ℂ}

private theorem leading_sum [CharZero K]
    (hg : ∀ i, ∀ j < n, g i ∈ test F j) (a : I → MvPowerSeries ι ℂ)
    (ρ : MvPowerSeries ι ℂ →+* K) (v : ι → PowerSeries K)
    (hf : ∀ i, ∀ j ≤ n, PowerSeries.coeff j (expand ρ v (F i)) = 0) :
    PowerSeries.coeff n (expand ρ v (∑ i, a i * g i)) =
      eval₂Hom ρ (fun p : ι × Fin n => PowerSeries.coeff p.2.val (v p.1))
        (∑ i, C (a i) * coefficientPolynomial n n (g i)) := by
  let u := eval₂Hom ρ (fun p : ι × Fin n => PowerSeries.coeff p.2.val (v p.1))
  have hv (i : ι) (k : ℕ) (hk : k < n) : u (velocity n i k) = PowerSeries.coeff k (v i) := by
    rw [velocity,dite_eq_left hk,show u = eval₂Hom ρ _ from rfl,eval₂Hom_X']
  change PowerSeries.coeff n (expansion ρ v _) = u _
  rw [map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul (expansion ρ v),map_mul u,specialize u ρ v (eval₂Hom_C _ _) hv le_rfl,
    show u (C (a i)) = ρ (a i) from eval₂Hom_C _ _ _]
  have hz (j : ℕ) (hj : j < n) : PowerSeries.coeff j (expand ρ v (g i)) = 0 :=
    mem_test_iff.mp (hg i j hj) K ρ v (fun k m hm => hf k m (hm.trans hj.le)) j le_rfl
  exact (leading (expand ρ v (a i)) _ hz).trans (by rw [constant_expand])

theorem through_sum_iff (hg : ∀ i, ∀ j < n, g i ∈ test F j)
    (a : I → MvPowerSeries ι ℂ) :
    (∑ i, a i * g i) ∈ through F n ↔
      (∑ i, C (a i) * coefficientPolynomial n n (g i)) ∈ (equations F n).radical := by
  simp only [through,Ideal.mem_iInf,test_radical_iff]
  have hl (j : ℕ) (hj : j < n) : (∑ i, a i * g i) ∈ test F j :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hg i j hj)
  constructor
  · intro h K _ _ ρ v hf
    rw [← leading_sum hg a ρ v hf]
    exact mem_test_iff.mp (h n le_rfl) K ρ v hf n le_rfl
  intro h j hj
  rcases hj.lt_or_eq with hj|rfl
  · exact hl j hj
  apply mem_test_iff.mpr
  intro K _ _ ρ v hf m hm
  rcases hm.lt_or_eq with hm|rfl
  · exact mem_test_iff.mp (hl m hm) K ρ v (fun i k hk => hf i k (hk.trans hm.le)) m le_rfl
  exact (leading_sum hg a ρ v hf).trans (h K ρ v hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
end
