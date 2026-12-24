module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Doubling
import Mathlib.Tactic.Ring

/-! Association of a twisted circle system. The mean of every cosine, also
with its own imaginary angle, is larger in the twisted system than in the
system without a twist. Two copies are combined by sums and differences of
the angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram FixedCenter.Large.Plane
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E]


/-- The sine of the angle moved by `i a`. -/
def slant (p : XY.Charge I) (a : ℝ) (x : I → Circle) : ℂ :=
  (Real.cosh a * XY.im (p x) : ℝ) + Complex.I * (Real.sinh a * XY.re (p x) : ℝ)

omit [Fintype I] in
theorem continuous_slant (p : XY.Charge I) (a : ℝ) : Continuous (slant p a) := by
  have hp : Continuous (fun z : I → Circle => p z) := map_continuous p
  exact (Complex.continuous_ofReal.comp (continuous_const.mul (XY.continuous_im.comp hp))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (XY.continuous_re.comp hp))))

omit [Fintype I] in
theorem conj_slant (p : XY.Charge I) (a : ℝ) (x : I → Circle) :
    conj (slant p a x) = -slant p a x⁻¹ := by
  apply Complex.ext <;> simp [slant, XY.re, XY.im]

omit [Fintype I] in
/-- The difference formula for the shifted cosines of two copies. -/
theorem shifted_sub (p : XY.Charge I) (s d : ℝ) (x y : I → Circle) :
    shifted p (s+d) (x*y) - shifted p (s-d) (x/y) = -2 * (slant p s x * slant p d y) := by
  have h1 : XY.re (p (x/y)) = XY.re (p x) * XY.re (p y) + XY.im (p x) * XY.im (p y) := by
    rw [map_div, XY.real_div]
  have h2 : XY.re (p (x*y)) = XY.re (p x) * XY.re (p y) - XY.im (p x) * XY.im (p y) := by
    rw [map_mul, XY.real_mul]
  have h3 : XY.im (p (x/y)) = XY.im (p x) * XY.re (p y) - XY.re (p x) * XY.im (p y) := by
    rw [map_div, div_eq_mul_inv]
    simp only [XY.re, XY.im, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have h4 : XY.im (p (x*y)) = XY.im (p x) * XY.re (p y) + XY.re (p x) * XY.im (p y) := by
    rw [map_mul]
    simp only [XY.re, XY.im, Circle.coe_mul, Complex.mul_im]
    ring
  simp only [shifted, slant, h1, h2, h3, h4, Real.cosh_sub, Real.sinh_sub, Real.cosh_add,
    Real.sinh_add]
  push_cast
  linear_combination 2 * Complex.sinh s * Complex.sinh d * XY.re (p x) * XY.re (p y) *
    Complex.I_sq

/-- Functions whose integral against a fixed kernel is real and nonnegative. -/
def pairCone {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (k : C(X,ℂ)) : AddSubmonoid C(X,ℂ) where
  carrier := {G | (∫ x, k x * G x ∂μ).im = 0 ∧ 0 ≤ (∫ x, k x * G x ∂μ).re}
  zero_mem' := by simp
  add_mem' := by
    rintro G H ⟨h1,h2⟩ ⟨k1,k2⟩
    have hi (F : C(X,ℂ)) : Integrable (fun x => k x * F x) μ :=
      (k.continuous.mul F.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have he : (∫ x, k x * (G + H) x ∂μ) = (∫ x, k x * G x ∂μ) + ∫ x, k x * H x ∂μ := by
      rw [← integral_add (hi G) (hi H)]
      simp only [ContinuousMap.add_apply, mul_add]
    exact ⟨by rw [he, Complex.add_im, h1, k1, add_zero], by
      rw [he, Complex.add_re]
      exact add_nonneg h2 k2⟩

theorem isClosed_pairCone {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (k : C(X,ℂ)) :
    IsClosed (pairCone μ k : Set C(X,ℂ)) := by
  have hc : Continuous (fun G : C(X,ℂ) => ∫ x, k x * G x ∂μ) := by
    refine (LipschitzWith.of_dist_le_mul (K := (‖k‖ * μ.real Set.univ).toNNReal)
      fun G H => ?_).continuous
    have hi (F : C(X,ℂ)) : Integrable (fun x => k x * F x) μ :=
      (k.continuous.mul F.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [dist_eq_norm, ← integral_sub (hi G) (hi H), Real.coe_toNNReal _ (by positivity)]
    refine (norm_integral_le_of_norm_le_const (C := ‖k‖ * dist G H) (ae_of_all _ fun x => ?_)).trans_eq
      (by ring)
    rw [← mul_sub, norm_mul, ← dist_eq_norm]
    exact mul_le_mul (k.norm_coe_le_norm x) (ContinuousMap.dist_apply_le_dist _) dist_nonneg
      (norm_nonneg _)
  exact (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hc))

/-- The product of the shifted cosines of two copies at half of the table. -/
def halves (q : E → XY.Charge I) (a : E → ℝ) (e : E) : C((I → Circle) × (I → Circle),ℂ) :=
  ⟨fun z => shifted (q e) (a e / 2) z.1 * shifted (q e) (a e / 2) z.2,
    ((continuous_shifted (q e)).comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_shifted (q e)).comp (continuous_const.prodMk continuous_snd))⟩

omit [Fintype I] [Fintype E] in
theorem halves_monomial (q : E → XY.Charge I) (a : E → ℝ) {F : C((I → Circle) × (I → Circle),ℂ)}
    (hF : F ∈ Submonoid.closure (Set.range (halves q a))) :
    ∃ Q : C(I → Circle,ℂ), (∀ x, conj (Q x) = Q x⁻¹) ∧ ∀ z, F z = Q z.1 * Q z.2 := by
  induction hF using Submonoid.closure_induction with
  | mem F hF =>
    obtain ⟨e,rfl⟩ := hF
    exact ⟨⟨shifted (q e) (a e / 2),(continuous_shifted (q e)).comp
      (continuous_const.prodMk continuous_id)⟩,fun x => conj_shifted _ _ _,fun z => rfl⟩
  | one => exact ⟨1,by simp,by simp⟩
  | mul F G _ _ hF hG =>
    obtain ⟨Q,hQ,hF⟩ := hF
    obtain ⟨R,hR,hG⟩ := hG
    refine ⟨Q * R,fun x => by simp [hQ, hR],fun z => ?_⟩
    rw [ContinuousMap.mul_apply, hF, hG]
    simp only [ContinuousMap.mul_apply]
    ring

/-- The kernel produced by the difference of the two cosines. -/
def slantPair (p : XY.Charge I) (c : ℝ) : C((I → Circle) × (I → Circle),ℂ) :=
  ⟨fun z => -2 * (slant p c z.1 * slant p c z.2), continuous_const.mul
    (((continuous_slant p c).comp continuous_fst).mul ((continuous_slant p c).comp continuous_snd))⟩

theorem halves_mem (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (a : E → ℝ)
    (p : XY.Charge I) (c : ℝ) :
    (⟨fun z : (I → Circle) × (I → Circle) => Complex.exp (∑ e : E,
      ((2 * A e : ℝ) : ℂ) * halves q a e z), by fun_prop⟩ : C((I → Circle) × (I → Circle),ℂ)) ∈
        pairCone ((XY.product I).prod (XY.product I)) (slantPair p c) := by
  refine exp_mem (S := Set.range (halves q a)) _ (isClosed_pairCone _ _) ?_ Finset.univ
    (fun e => 2 * A e) (fun e => mul_nonneg zero_le_two (hA e)) _ (fun e => ⟨e,rfl⟩)
  intro F hF r hr
  obtain ⟨Q,hQ,hF⟩ := halves_monomial q a hF
  let m := ∫ x, slant p c x * Q x ∂XY.product I
  have hm : conj m = -m := by
    rw [← integral_conj, ← integral_neg, ← integral_inv_eq_self]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [map_mul, conj_slant, hQ, inv_inv, neg_mul]
  have hr0 : m.re = 0 := by
    have h := congrArg Complex.re hm
    rw [Complex.conj_re, Complex.neg_re] at h
    linarith only [h]
  have hv : (∫ z, slantPair p c z * ((r:ℂ) • F) z ∂(XY.product I).prod (XY.product I)) =
      ((2 * r * m.im^2 : ℝ) : ℂ) := by
    have h1 : (∫ z, slantPair p c z * ((r:ℂ) • F) z ∂(XY.product I).prod (XY.product I)) =
        (-2 * r : ℂ) * (m * m) := by
      rw [← integral_prod_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [ContinuousMap.smul_apply, smul_eq_mul, hF, slantPair, ContinuousMap.coe_mk]
      ring
    have h2 : m = Complex.I * m.im := Complex.ext (by simp [hr0]) (by simp)
    rw [h1, h2]
    push_cast
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add]
    linear_combination (-2 * r * (m.im:ℂ)^2) * Complex.I_sq
  exact ⟨(congrArg Complex.im hv).trans (Complex.ofReal_im _),
    (show 0 ≤ 2 * r * m.im^2 by positivity).trans_eq
      ((congrArg Complex.re hv).trans (Complex.ofReal_re _)).symm⟩

/-- The twisted mean of a cosine with imaginary angle `c` is at least the mean
without a twist. The normalizations are multiplied out. -/
theorem shifted_association (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (a : E → ℝ)
    (p : XY.Charge I) (c : ℝ) :
    (tablePartition q A a).re * (∫ x, shifted p 0 x * tableWeight q A 0 x ∂XY.product I).re ≤
      XY.partition q A 1 * (∫ x, shifted p c x * tableWeight q A a x ∂XY.product I).re := by
  let ρ := (XY.product I).prod (XY.product I)
  let K (z : (I → Circle) × (I → Circle)) : ℂ :=
    (shifted p c z.2 - shifted p 0 z.1) * (tableWeight q A 0 z.1 * tableWeight q A a z.2)
  have cs (c : ℝ) : Continuous (shifted p c) :=
    (continuous_shifted p).comp (continuous_const.prodMk continuous_id)
  have hK : Continuous K := (((cs c).comp continuous_snd).sub ((cs 0).comp continuous_fst)).mul
    (((continuous_tableWeight q A 0).comp continuous_fst).mul
      ((continuous_tableWeight q A a).comp continuous_snd))
  have hd := XY.doubleAngles_preserving I
  have he : (∫ z, K (XY.doubleAngles I z) ∂ρ) = ∫ z, K z ∂ρ := by
    rw [← integral_map hd.aemeasurable hK.aestronglyMeasurable, hd.map_eq]
  have h1 : (∫ z, K z ∂ρ) = (XY.partition q A 1 : ℂ) *
        (∫ x, shifted p c x * tableWeight q A a x ∂XY.product I) -
      (∫ x, shifted p 0 x * tableWeight q A 0 x ∂XY.product I) * tablePartition q A a := by
    rw [← tablePartition_zero, tablePartition, tablePartition, ← integral_prod_mul,
      ← integral_prod_mul, ← integral_sub]
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [K]
      ring
    · exact (((continuous_tableWeight q A 0).comp continuous_fst).mul (((cs c).mul
        (continuous_tableWeight q A a)).comp continuous_snd)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    · exact ((((cs 0).mul (continuous_tableWeight q A 0)).comp continuous_fst).mul
        ((continuous_tableWeight q A a).comp continuous_snd)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
  have h2 (z : (I → Circle) × (I → Circle)) : K (XY.doubleAngles I z) = slantPair p (c/2) z *
      Complex.exp (∑ e : E, ((2 * A e : ℝ) : ℂ) * halves q a e z) := by
    have h3 : shifted p c (z.1*z.2) - shifted p 0 (z.1/z.2) = slantPair p (c/2) z := by
      have h := shifted_sub p (c/2) (c/2) z.1 z.2
      rwa [add_halves, sub_self] at h
    have h4 : tableWeight q A 0 (z.1/z.2) * tableWeight q A a (z.1*z.2) =
        Complex.exp (∑ e : E, ((2 * A e : ℝ) : ℂ) * halves q a e z) := by
      rw [tableWeight, tableWeight, ← Complex.exp_add, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
      have h := shifted_add (q e) (a e/2) (a e/2) z.1 z.2
      rw [add_halves, sub_self] at h
      rw [← mul_add, Pi.zero_apply, h]
      simp only [halves, ContinuousMap.coe_mk]
      push_cast
      ring
    change (shifted p c (z.1*z.2) - shifted p 0 (z.1/z.2)) *
      (tableWeight q A 0 (z.1/z.2) * tableWeight q A a (z.1*z.2)) = _
    rw [h3, h4]
  have hm := (halves_mem q hA a p (c/2)).2
  simp only [ContinuousMap.coe_mk, ← h2] at hm
  change 0 ≤ (∫ z, K (XY.doubleAngles I z) ∂ρ).re at hm
  rw [he, h1, Complex.sub_re, Complex.re_ofReal_mul, Complex.mul_re, tablePartition_im q hA a,
    mul_zero, sub_zero] at hm
  linarith only [hm]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
