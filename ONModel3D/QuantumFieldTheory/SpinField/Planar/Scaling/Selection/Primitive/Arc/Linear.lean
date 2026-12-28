module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Formal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Real

/-! The equation on the coefficients of the force is linear over the
convergent series ring. Keep the generators and their derivatives fixed,
and apply Artin approximation simultaneously to all coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open MvPowerSeries UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc UniqueCFT.Rigidity.Approx

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : ι → ι → ℂ}
    {V : ι → κ → MvPowerSeries ι ℂ} {h : κ → MvPowerSeries ι ℂ}

theorem approximate_linear (hh : ∀ k, Conv (h k))
    (hv : ∀ i j, skewDerivative (fun i k => ∑ l, C (B i l) * V l k) h i j ∈
      Ideal.span (Set.range h)) :
    ∃ W : ι → κ → MvPowerSeries ι ℂ, (∀ i k, Conv (W i k)) ∧
      (∀ i k, constantCoeff (W i k) = constantCoeff (V i k)) ∧
      ∀ i j, skewDerivative (fun i k => ∑ l, C (B i l) * W l k) h i j ∈
        Ideal.span (Set.range h) := by
  classical
  let u := (convergent ι).val.toRingHom
  let A (i j : ι) : convergent ι := ⟨C (B i j),Conv.C _⟩
  let H (k : κ) : convergent ι := ⟨h k,hh k⟩
  let D (k : κ) (j : ι) : convergent ι := ⟨pderiv j (h k),(hh k).pderiv j⟩
  let I := (ι × κ) ⊕ (ι × ι × κ)
  let M (i j : ι) : MvPolynomial I (convergent ι) :=
    ∑ k, (∑ l, MvPolynomial.C (A i l) * MvPolynomial.X (.inl (l,k))) * MvPolynomial.C (D k j)
  let P (z : ι × ι) : MvPolynomial I (convergent ι) :=
    M z.1 z.2 - M z.2 z.1 -
      ∑ k, MvPolynomial.X (.inr (z.1,z.2,k)) * MvPolynomial.C (H k)
  choose Y hY using fun i j => (Submodule.mem_span_range_iff_exists_fun _).mp (hv i j)
  let x : I → MvPowerSeries ι ℂ :=
    Sum.elim (fun p => V p.1 p.2) (fun p => Y p.1 p.2.1 p.2.2)
  have he (z : ι × ι) : MvPolynomial.eval₂Hom u x (P z) = 0 := by
    simp only [P,M,map_sub,map_sum,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
    exact sub_eq_zero.mpr (hY z.1 z.2).symm
  obtain ⟨y,hc,hy⟩ := Approx.preserves ι P x he
  let W := fun i k => u (y (.inl (i,k)))
  refine ⟨W,fun i k => (y (.inl (i,k))).property,fun i k => hc (.inl (i,k)),?_⟩
  intro i j
  have hrel := congrArg u (hy (i,j))
  simp only [P,M,map_sub,map_sum,map_mul,map_zero,MvPolynomial.eval_C,MvPolynomial.eval_X] at hrel
  have hEq : skewDerivative (fun i k => ∑ l, C (B i l) * W l k) h i j =
      ∑ k, u (y (.inr (i,j,k))) * h k := sub_eq_zero.mp hrel
  rw [hEq]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self k))

variable [DecidableEq ι] {U : ι → κ → MvPowerSeries ι ℂ}
    {F : ι → MvPowerSeries ι ℂ} {A : ι → ι → ℝ} {a : κ → (ι → ℝ) → ℝ}

/-- Real generators and real constants allow projection of a complex
solution onto the real coefficient space. -/
theorem FormalPairingTest.approximate
    (ht : FormalPairingTest F (fun i j => (A i j : ℂ)))
    (hP : ∃ P : ι → ι → ℂ, ∀ i j,
      (∑ l, (A i l : ℂ) * P l j) = if i = j then 1 else 0)
    (ha : ∀ k, AnalyticAt ℝ (a k) 0)
    (hF : ∀ i, F i = ∑ k, U i k * scalar (a k))
    (hU : ∀ i k, (constantCoeff (U i k)).im = 0)
    (hint : ∀ k, Dependent F (scalar (a k)))
    (hgen : ∀ x, Dependent F x → x ∈ Ideal.span (Set.range fun k => scalar (a k))) :
    ∃ W : ι → κ → MvPowerSeries ι ℂ, (∀ i k, Conv (W i k)) ∧
      (∀ i k, constantCoeff (realSeries (W i k)) = constantCoeff (U i k)) ∧
      ∀ i j, skewDerivative (fun i k => ∑ l, C (A i l : ℂ) * realSeries (W l k))
        (fun k => scalar (a k)) i j ∈ Ideal.span (Set.range fun k => scalar (a k)) := by
  obtain ⟨V,hc,hsk⟩ := ht.freeze hP hF hint hgen
  obtain ⟨W,hw,hc',hsk'⟩ := approximate_linear (fun k => conv_taylor (ha k)) hsk
  refine ⟨W,hw,?_,?_⟩
  · intro i k
    rw [constant_realSeries,hc',hc]
    simpa only [hU i k,Complex.ofReal_zero,zero_mul,add_zero] using
      Complex.re_add_im (constantCoeff (U i k))
  · intro i j
    rw [← realSeries_skew]
    exact realSeries_mem (hsk' i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
