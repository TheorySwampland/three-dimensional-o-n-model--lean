module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Adic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Monad

/-! Membership in the radical of a polynomial ideal after extension
can be approximated together with all its witnesses. Only finitely
many coefficients of each witness are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open IsLocalRing MvPolynomial UniqueCFT.Rigidity.Approx

variable {ι I β : Type} [Fintype ι]

theorem approximate_equation [Finite I] (N : ℕ)
    (P Q : MvPolynomial β (MvPolynomial I (convergent ι)))
    (x : I → MvPowerSeries ι ℂ)
    (hx : map (eval₂Hom (inclusion ι) x) P = map (eval₂Hom (inclusion ι) x) Q) :
    ∃ y : I → convergent ι,
      map (eval₂Hom (inclusion ι) (inclusion ι ∘ y)) P =
        map (eval₂Hom (inclusion ι) (inclusion ι ∘ y)) Q ∧
      ∀ i, x i - inclusion ι (y i) ∈ maximalIdeal (MvPowerSeries ι ℂ)^N := by
  classical
  let s := P.support ∪ Q.support
  let T (d : s) := P.coeff d - Q.coeff d
  have ht (d : s) : eval₂Hom (inclusion ι) x (T d) = 0 := by
    unfold T
    rw [map_sub,sub_eq_zero,← coeff_map,← coeff_map,hx]
  obtain ⟨y,hy,ha⟩ := approximate N T x ht
  refine ⟨y,MvPolynomial.ext _ _ fun d => ?_,ha⟩
  rw [coeff_map,coeff_map]
  by_cases hd : d ∈ s
  · have he := congrArg (inclusion ι) (hy ⟨d,hd⟩)
    unfold T at he
    rw [eval,map_eval₂Hom,map_zero,map_sub,sub_eq_zero] at he
    exact he
  rw [notMem_support_iff.mp (fun h => hd (Finset.mem_union_left _ h)),
    notMem_support_iff.mp (fun h => hd (Finset.mem_union_right _ h))]

variable [Fintype I]

theorem approximate_radical (N : ℕ) (J : Ideal (MvPolynomial β (convergent ι)))
    (P : I → MvPolynomial β (convergent ι)) (x : I → MvPowerSeries ι ℂ)
    (hx : (∑ i, C (x i) * map (inclusion ι) (P i)) ∈ (J.map (map (inclusion ι))).radical) :
    ∃ y : I → convergent ι,
      (∑ i, C (inclusion ι (y i)) * map (inclusion ι) (P i)) ∈
        (J.map (map (inclusion ι))).radical ∧
      ∀ i, x i - inclusion ι (y i) ∈ maximalIdeal (MvPowerSeries ι ℂ)^N := by
  classical
  obtain ⟨k,hk⟩ := hx
  obtain ⟨s,hs,c,hc⟩ :=
    (Submodule.mem_span_image_iff_exists_fun (MvPolynomial β (MvPowerSeries ι ℂ))
      (v := map (inclusion ι)) (s := (J : Set (MvPolynomial β (convergent ι))))).mp hk
  let L := I ⊕ (Σ j, ↥(c j).support)
  let Q (j : s) : MvPolynomial β (MvPolynomial L (convergent ι)) :=
    ∑ d : (c j).support, monomial d.val (X (.inr ⟨j,d⟩))
  let t (i : I) : MvPolynomial L (convergent ι) := X (.inl i)
  let T : MvPolynomial β (MvPolynomial L (convergent ι)) :=
    (∑ i, C (t i) * map C (P i))^k
  let U : MvPolynomial β (MvPolynomial L (convergent ι)) :=
    ∑ j : s, Q j * map C j.val
  let z : L → MvPowerSeries ι ℂ :=
    Sum.elim x (fun d => (c d.1).coeff d.2)
  have hq (j : s) : map (eval₂Hom (inclusion ι) z) (Q j) = c j := by
    simp only [Q,map_sum,map_monomial,eval₂Hom_X']
    exact ((c j).support.sum_coe_sort (fun d => monomial d ((c j).coeff d))).trans
      (as_sum (c j)).symm
  have hz : map (eval₂Hom (inclusion ι) z) T = map (eval₂Hom (inclusion ι) z) U := by
    simp only [T,t,U,map_pow,map_sum,map_mul,map_C,map_map,eval₂Hom_comp_C,eval₂Hom_X',hq]
    exact hc.symm
  obtain ⟨w,hw,ht⟩ := approximate_equation N T U z hz
  simp only [T,t,U,map_pow,map_sum,map_mul,map_C,map_map,eval₂Hom_comp_C,eval₂Hom_X'] at hw
  refine ⟨w ∘ Sum.inl,⟨k,?_⟩,fun i => ht (.inl i)⟩
  rw [show (∑ i, C (inclusion ι ((w ∘ Sum.inl) i)) * map (inclusion ι) (P i))^k =
    ∑ j : s, map (eval₂Hom (inclusion ι) (inclusion ι ∘ w)) (Q j) *
      map (inclusion ι) j.val from hw]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hs j.property))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
end
