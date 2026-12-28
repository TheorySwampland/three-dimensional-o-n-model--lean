module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Axial.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Axial.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The axial coefficients from index four on are genuine positive
moments of the joint measure for every nonnegative cosine filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

open Spectrum
variable {ν : Grid.Law} {t i : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Layer ν t H} {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    {J : Joint L K} {w : HalfWord t}

open Diagonal (axial d)
open scoped ComplexOrder

def multiplier (J : Joint L K) (i : Fin 3) (x : K) : ℝ :=
  polynomial (J.level x) (cosine J i x) ^ 4

theorem multiplier_continuous (J : Joint L K) (i : Fin 3) : Continuous (multiplier J i) := by
  unfold multiplier polynomial
  have he := cosine_continuous J i
  fun_prop

def jointData (J : Joint L K) (i : Fin 3) (w : HalfWord t) (n : ℕ) : Data K where
  μ := J.μ (L.V w)
  integrable _ h := h.integrable_of_hasCompactSupport (.of_compactSpace _)
  density x := (J.level x : ℂ)^n * (multiplier J i x : ℂ)
  continuous := ((Complex.continuous_ofReal.comp J.level.continuous).pow n).mul
    (Complex.continuous_ofReal.comp (multiplier_continuous J i))
  phase := phase J i
  regular := phase_continuous J i
  unit := phase_unit J i
  y := cosine J i
  coordinate := cosine_continuous J i
  range := cosine_range J i
  next := cosine_next J i

theorem agree (J : Joint L K) (hi : i ≠ t) (w : HalfWord t)
    (hc : Summable (Function.uncurry (d (axial ν t i w)))) (n : ℕ) :
    (anglesData hc ((n:ℤ)+4)).Same (jointData J i w n) := by
  intro j
  simp only [anglesData, jointData, row_moment hc, represents_d J hi w n j]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [multiplier, Complex.ofReal_pow]
  ring

theorem coefficient_integral (J : Joint L K) (hi : i ≠ t) (w : HalfWord t)
    (hc : Summable (Function.uncurry (d (axial ν t i w))))
    {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    coefficient (d (axial ν t i w)) f ((n:ℤ)+4) =
      ((∫ x, (f (cosine J i x) * multiplier J i x) * J.level x ^ n ∂J.μ (L.V w) : ℝ) : ℂ) := by
  rw [coefficient_eq hc, (agree J hi w hc n).test_eq hf, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Data.term, jointData, phase_zero, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem find_cut {u y : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : 1 + u^2 + 2*u*y < 4*u) :
    ∃ b δ : ℝ, 0 < b ∧ y < δ ∧ Real.exp (-b) < u ∧ Real.cosh b + δ < 2 := by
  have hp : 0 < u := hu.lt_of_ne (fun e => by rw [← e] at h; norm_num at h)
  let a := -Real.log u
  have ha : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos hp.le hu')
  have he : 2*u * Real.cosh a = 1 + u^2 := by
    rw [Real.cosh_eq]
    unfold a
    rw [neg_neg, Real.exp_neg, Real.exp_log hp]
    field_simp
  have ht : Real.cosh a + y < 2 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*u)
    linarith only [he,h]
  have hm := ((Real.continuous_cosh.add (continuous_const (y := y))).tendsto a).eventually_lt_const ht
  obtain ⟨b,hb,hb'⟩ := ((show ∀ᶠ b in 𝓝[>] a, a < b from self_mem_nhdsWithin).and
    (hm.filter_mono nhdsWithin_le_nhds)).exists
  change Real.cosh b + y < 2 at hb'
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show y < 2 - Real.cosh b by linarith)
  refine ⟨b,δ,ha.trans_lt hb,hδ,?_,by linarith⟩
  exact (Real.exp_lt_exp.mpr (neg_lt_neg hb)).trans_eq (by
    simp only [a, neg_neg, Real.exp_log hp])

open Diagonal (repair diagonal)

def Filled (c : Diagonal.Table) : Prop :=
  ∀ a, Diamond.Slice (Diagonal.fourier (repair (diagonal c a))) ∧
    Diamond.Slice (Function.swap (Diagonal.fourier (repair (diagonal c a))))

theorem combine {c : Diagonal.Table}
    (hc : ∀ a, Summable (Function.uncurry (repair (diagonal c a)))) (hf : Filled c)
    {b δ : ℝ} (hb : 0 < b) (hδ : Real.cosh b + δ < 2) :
    Extends (Diagonal.fourier (d c)) b (region δ) := by
  have hd : δ < 1 := by linarith only [hδ,Real.one_le_cosh b]
  have hp (p : ℝ) (h : p ∈ region δ) : Real.cosh b + Real.cos p < 2 :=
    by linarith only [hδ, show Real.cos p ≤ δ from h.2]
  have he (a) := Diamond.extend (hf a).1 (hf a).2 hb (region_compact δ) (region_subset hd) hp
  obtain ⟨U,G,hu,hs,hg,hdg,hrg⟩ := he 0
  obtain ⟨V,F,hv,hs',hf,hdf,hrf⟩ := he 1
  let factor (z : ℂ) := Complex.exp (-(1:ℂ) * z * Complex.I)
  have hfactor : Differentiable ℂ factor := by unfold factor; fun_prop
  refine ⟨U ∩ V, fun z p => G z p + factor z * F z p, hu.inter hv,
    fun t ht => ⟨hs t ht, hs' t ht⟩, ?_, ?_, ?_⟩
  · have hg' := hg.mono (show (U ∩ V) ×ˢ region δ ⊆ U ×ˢ region δ from
      fun _ h => ⟨h.1.1,h.2⟩)
    have hf' := hf.mono (show (U ∩ V) ×ˢ region δ ⊆ V ×ˢ region δ from
      fun _ h => ⟨h.1.2,h.2⟩)
    exact hg'.add ((hfactor.continuous.comp continuous_fst).continuousOn.mul hf')
  · intro p h
    exact ((hdg p h).mono inter_subset_left).add
      (hfactor.differentiableOn.mul ((hdf p h).mono inter_subset_right))
  filter_upwards [hrg, hrf] with q hg hf p h
  rw [hg p h, hf p h, Diagonal.fourier_d (hc 0) (hc 1)]
  simp only [factor, Diagonal.wave, Int.cast_one]

theorem exclude (J : Joint L K) (hi : i ≠ t)
    (hc : ∀ w a, Summable (Function.uncurry (repair (diagonal (axial ν t i w) a))))
    (hf : ∀ w, Filled (axial ν t i w))
    {b δ : ℝ} (hb : 0 < b) (hδ : Real.cosh b + δ < 2) (z : K) :
    J.level z ≤ Real.exp (-b) ∨ δ ≤ cosine J i z := by
  have hs : IsClosed {x | J.level x ≤ Real.exp (-b) ∨ δ ≤ cosine J i x} :=
    (isClosed_le J.level.continuous continuous_const).union
      (isClosed_le continuous_const (cosine_continuous J i))
  refine J.support hs (fun w => ?_) z
  have hsum := Diagonal.d_summable (hc w 0) (hc w 1)
  have hpos (x : K) : 0 ≤ multiplier J i x := by unfold multiplier; positivity
  have hzero := vanish hsum hb (combine (hc w) (hf w) hb hδ)
    (((cutoff_continuous δ).comp (cosine_continuous J i)).mul (multiplier_continuous J i))
    J.level.continuous (fun x => mul_nonneg (cutoff_nonneg _ _) (hpos x))
    J.level_nonneg (μ := J.μ (L.V w))
    (coefficient_integral J hi w hsum (cutoff_continuous δ))
  filter_upwards [hzero] with x hx
  rcases hx with h | h
  · exact Or.inl h.le
  refine Or.inr (le_of_not_gt fun hsmall => ?_)
  have hd : δ < 1 := by linarith only [hδ,Real.one_le_cosh b]
  have h₁ : 0 < cutoff δ (cosine J i x) :=
    (sub_pos.mpr hsmall).trans_le (le_max_right _ _)
  have h₂ : 0 < multiplier J i x :=
    pow_pos (polynomial_pos (J.level_nonneg x) (hsmall.trans hd)) _
  exact (mul_pos h₁ h₂).ne' h

/-- The full joint spectrum satisfies the lattice cone inequality
for the selected transverse direction. No logarithm is assigned at
transfer zero. -/
theorem bound (J : Joint L K) (hi : i ≠ t)
    (hc : ∀ w a, Summable (Function.uncurry (repair (diagonal (axial ν t i w) a))))
    (hf : ∀ w a, Diamond.Slice (Diagonal.fourier (repair (diagonal (axial ν t i w) a))) ∧
      Diamond.Slice (Function.swap (Diagonal.fourier (repair (diagonal (axial ν t i w) a))))) :
    J.Axial i := by
  intro z
  by_contra! hbad
  obtain ⟨b,δ,hb,hy,he,hδ⟩ := find_cut (y := cosine J i z) (J.level_nonneg z) (J.level_le z) hbad
  exact (exclude J hi hc hf hb hδ z).elim he.not_ge hy.not_ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial
end
