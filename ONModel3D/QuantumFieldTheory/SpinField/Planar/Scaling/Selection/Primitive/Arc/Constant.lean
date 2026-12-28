module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Bound

/-! For a replacement obtained with a frozen pairing the skew estimate
holds with that exact constant pairing. This retains analyticity and
symmetry whenever the initial bilinear form is symmetric. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open IsLocalRing MvPowerSeries Module UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc UniqueCFT.Rigidity.Approx

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) {f : E → E} {B : E →L[ℝ] E →L[ℝ] ℝ}

private theorem constant_relative_of_test
    (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hd : HasFDerivAt f (0 : E →L[ℝ] E) 0)
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u)
    (ht : ∀ n, ∀ φ : MvPowerSeries ι ℂ →ₐ[ℂ] Jet ℂ n, IsLocalHom φ →
      (∀ i, φ (scalar (residual b f i)) = 0) → ∀ i j,
      φ (skewEntry (fun i j => C (B (b j) (b i) : ℂ))
        (fun i j => scalar (column b f i j)) i j) = 0) :
    Relative (fun _ => B) f := by
  let r (i : ι) := convergentScalar (analytic_residual b hf i)
  let D (i j : ι) := convergentScalar (analytic_column b hf i j)
  let g (i j : ι) : convergent ι := ⟨C (B (b j) (b i) : ℂ),Conv.C _⟩
  let u := (convergent ι).val.toRingHom
  have : IsDomain (MvPowerSeries ι ℂ) := NoZeroDivisors.to_isDomain _
  have he (i j : ι) : Dependent r (skewEntry g D i j) := by
    have h : Dependent (u ∘ r) (u (skewEntry g D i j)) := by
      apply dependent_of_jets (residual_series ι)
      intro n φ hl hφ
      simp only [skewEntry,productEntry,map_sub,map_sum,map_mul]
      simpa only [skewEntry,productEntry,map_sub,map_sum,map_mul] using! ht n φ hl hφ i j
    obtain ⟨n,hn⟩ := h
    refine ⟨n,PreservesConstants.mem_ideal (Approx.preserves ι) _ _ ?_⟩
    rw [map_pow,Ideal.map_mul,Ideal.map_pow,Ideal.map_sup,Ideal.map_span,
      ← Set.range_comp,Ideal.map_span,Set.image_singleton]
    exact hn
  let A (i j : ι) (_ : E) := (B (b j) (b i) : ℂ)
  have w : BoundedImage (inBasis b (realize ι)) :=
    inBasis_bounded b fun p => by
      obtain ⟨v,hv,hc,_⟩ := smooth_realization p
      exact ⟨v,hv,hc⟩
  have hr (i : ι) : inBasis b (realize ι) (r i) = ↑(fun x => (b.repr (f x) i : ℂ)) :=
    inBasis_rep b (u := fun x => (b.repr (f x) i : ℂ)) (realize_scalar (analytic_residual b hf i))
  have hD (i j : ι) : inBasis b (realize ι) (D i j) = ↑(fun x => jacobian b f x i j) :=
    inBasis_rep b (u := fun x => jacobian b f x i j) (realize_scalar (analytic_column b hf i j))
  have hg (i j : ι) : inBasis b (realize ι) (g i j) = ↑(A i j) := by
    apply inBasis_eq b (u := fun _ => (B (b j) (b i) : ℂ))
    rw [realize_eq]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => eval_C _ x)
  have hm (x : E) : realMatrix b (fun i j => A i j x) = B :=
    realMatrix_eq b _ fun i j => Complex.ofReal_re _
  refine ⟨contDiffAt_const,hf.contDiffAt,hz,hd,coercive hp,?_⟩
  simpa only [hm,Real.norm_eq_abs,skew_apply] using w.real_skew b (F := f) hr hD hg he

variable {F : ι → MvPowerSeries ι ℂ} {h : κ → MvPowerSeries ι ℂ}
    {V : ι → κ → MvPowerSeries ι ℂ}

theorem constant_relative_of_replacement
    (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hd : HasFDerivAt f (0 : E →L[ℝ] E) 0)
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u) (hint : ∀ k, Dependent F (h k))
    (hmod : ∀ i, F i - scalar (residual b f i) ∈
      maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range h))
    (hV : ∀ i, scalar (residual b f i) = ∑ k, V i k * h k)
    (hsk : ∀ i j, skewDerivative (fun i k => ∑ l, C (B (b l) (b i) : ℂ) * V l k)
      h i j ∈ Ideal.span (Set.range h)) :
    Relative (fun _ => B) f := by
  apply constant_relative_of_test b hf hz hd hp
  intro n φ hl hz i j
  have hh := jet_zero_of_replacement hint hmod φ hl hz
  have hk : ∀ k, φ (h k) = 0 := fun k => hh _ (Ideal.subset_span (Set.mem_range_self k))
  simp only [skewEntry,productEntry,scalar_column b hf]
  exact (skewDerivative_in_jet (g := fun i l => C (B (b l) (b i) : ℂ))
    (L := fun i k => ∑ l, C (B (b l) (b i) : ℂ) * V l k)
    φ hk hV (fun _ _ => rfl) i j).trans (hh _ (hsk i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
