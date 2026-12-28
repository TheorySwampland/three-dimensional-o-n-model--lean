module

public import UniqueCFT.Analysis.Rigidity.Approx.Artin
public import UniqueCFT.Analysis.Rigidity.Approx.Complete
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Filtration

/-! Keeping a finite jet during polynomial approximation. Write each
unknown as a constant plus a combination of the source coordinates,
then approximate all the coefficients at one lower order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open IsLocalRing MvPolynomial UniqueCFT.Rigidity.Approx

variable {ι I J : Type} [Fintype ι] [Finite I] [Finite J]

abbrev inclusion (ι : Type) := (convergent ι).val.toRingHom

theorem approximate (N : ℕ) (P : J → MvPolynomial I (convergent ι))
    (x : I → MvPowerSeries ι ℂ) (hx : ∀ j, eval₂Hom (inclusion ι) x (P j) = 0) :
    ∃ y : I → convergent ι, (∀ j, eval y (P j) = 0) ∧
      ∀ i, x i - inclusion ι (y i) ∈ maximalIdeal (MvPowerSeries ι ℂ)^N := by
  induction N generalizing I J with
  | zero =>
    obtain ⟨y,_,hy⟩ := preserves ι P x hx
    exact ⟨y,hy,fun i => by simp⟩
  | succ N ih =>
    let a (i : I) : convergent ι :=
      ⟨MvPowerSeries.C (MvPowerSeries.constantCoeff (x i)),Conv.C _⟩
    let b (k : ι) : convergent ι := ⟨MvPowerSeries.X k,Conv.X k⟩
    have hm (i : I) : x i - inclusion ι (a i) ∈ Ideal.span (Set.range MvPowerSeries.X) := by
      rw [← maximal_variables,UniqueCFT.Rigidity.Approx.maximal_iff,map_sub]
      exact sub_eq_zero.mpr (MvPowerSeries.constantCoeff_C _).symm
    choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun _).mp (hm i)
    let L := I ⊕ I × ι
    let Q : J ⊕ I → MvPolynomial L (convergent ι) :=
      Sum.elim (fun j => rename Sum.inl (P j)) (fun i =>
        X (.inl i) - C (a i) - ∑ k, X (.inr (i,k)) * C (b k))
    let z : L → MvPowerSeries ι ℂ := Sum.elim x (fun p => c p.1 p.2)
    have hz (j : J ⊕ I) : eval₂Hom (inclusion ι) z (Q j) = 0 := by
      cases j with
      | inl j =>
        simp only [Q,Sum.elim_inl,eval₂Hom_rename]
        exact hx j
      | inr i =>
        simp only [Q,Sum.elim_inr,map_sub,map_sum,map_mul,eval₂Hom_X',eval₂Hom_C]
        exact sub_eq_zero.mpr (hc i).symm
    obtain ⟨y,hy,ht⟩ := ih Q z hz
    refine ⟨y ∘ Sum.inl,fun j => ?_,fun i => ?_⟩
    · simpa only [Q,Sum.elim_inl,eval_rename] using hy (.inl j)
    have he := congrArg (inclusion ι) (hy (.inr i))
    simp only [Q,Sum.elim_inr,map_sub,map_sum,map_mul,eval_X,eval_C,map_zero,
      sub_eq_zero] at he
    have hp : (∑ k, c i k * inclusion ι (b k)) = x i - inclusion ι (a i) := hc i
    rw [Function.comp_apply,← sub_sub_sub_cancel_right (x i) _ (inclusion ι (a i)),he,← hp,
      ← Finset.sum_sub_distrib,pow_succ]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [← sub_mul]
    exact Ideal.mul_mem_mul (ht (.inr (i,k)))
      ((UniqueCFT.Rigidity.Approx.maximal_iff _).mpr (MvPowerSeries.constantCoeff_X k))

theorem mem_of_adic {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {x : R} {J : Ideal R}
    (h : ∀ N : ℕ, ∃ y ∈ J, x-y ∈ maximalIdeal R ^ N) : x ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,← Submodule.mem_bot (R := R),
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top',
    Submodule.mem_iInf]
  intro N
  obtain ⟨y,hy,hxy⟩ := h N
  rw [← sub_add_cancel x y,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hy,add_zero]
  rw [← mul_one (Ideal.Quotient.mk J (x-y))]
  exact Submodule.smul_mem_smul hxy (show (1 : R ⧸ J) ∈ (⊤ : Submodule R (R ⧸ J)) from trivial)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
end
