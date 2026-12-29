module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Interval
public import UniqueCFT.Analysis.Modular.Borchers.Total
import UniqueCFT.Analysis.Modular.Borchers.Amplitude
import UniqueCFT.Conformal.Modular.Inclusion.AxisUnique
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Positivity

/-! The exchange of the two translations at imaginary times. Each variable
is continued from a real ray, with a bounded analytic test vector for the
dilation on either side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Modular UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (unique_on_ray)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain (TubeAxis)
open Complex Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section Moving

variable {V : ℂ → E →L[ℂ] E} {D : Set ℂ} {f : ℂ → E} {z : ℂ}

/-- A strongly continuous family of contractions at a moving vector. -/
theorem moving_continuous (hb : ∀ w ∈ D, ∀ x, ‖V w x‖ ≤ ‖x‖)
    (hv : ContinuousWithinAt (fun w => V w (f z)) D z) (hf : ContinuousWithinAt f D z) :
    ContinuousWithinAt (fun w => V w (f w)) D z := by
  have ht : Tendsto (fun w => V w (f w - f z)) (𝓝[D] z) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.mp hf)
    filter_upwards [self_mem_nhdsWithin] with w hw using hb w hw _
  have he := ht.add hv
  change Tendsto (fun w => V w (f w)) (𝓝[D] z) (𝓝 (V z (f z)))
  simpa only [map_sub, sub_add_cancel, zero_add] using he

/-- The product rule for a strongly holomorphic family of contractions. -/
theorem moving_differentiable (ho : IsOpen D) (hb : ∀ w ∈ D, ∀ x, ‖V w x‖ ≤ ‖x‖)
    (hv : ∀ x, DifferentiableOn ℂ (fun w => V w x) D) (hf : DifferentiableOn ℂ f D) :
    DifferentiableOn ℂ (fun w => V w (f w)) D := by
  intro z hz
  have hm := ho.mem_nhds hz
  have hd := ((hf z hz).differentiableAt hm).hasDerivAt.tendsto_slope
  have hs := ((hv (f z) z hz).differentiableAt hm).hasDerivAt.tendsto_slope
  have hc : Tendsto (fun w => V w (slope f z w)) (𝓝[≠] z) (𝓝 (V z (deriv f z))) := by
    have ht : Tendsto (fun w => V w (slope f z w - deriv f z)) (𝓝[≠] z) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.mp hd)
      filter_upwards [nhdsWithin_le_nhds hm] with w hw using hb w hw _
    have hq := ((hv (deriv f z) z hz).differentiableAt hm).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z}ᶜ))
    have he := ht.add hq
    simpa only [map_sub, sub_add_cancel, zero_add] using he
  refine (hasDerivAt_iff_tendsto_slope.mpr
    ((hc.add hs).congr' (.of_forall fun w => ?_))).differentiableAt.differentiableWithinAt
  simp only [slope_def_module, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

end Moving

variable [CompleteSpace E] {Ω : E} {J : Conjugation E} {l u : Flow (Motion E)}
    {S : StandardSubspace E} {A B : TubeAxis E}

private theorem real_exchange (h : Exchanges Ω J l u) (hS : ∀ t x, l t x = motion S t x)
    (hA : ∀ (t : ℝ) x, A.act t x = turn J (u (-t)) x) (hB : ∀ (t : ℝ) x, B.act t x = u t x)
    {v w : ℝ} (hz : 0 < 1 - v * w) (x y : E) :
    Borchers.pairing S (zeroOperator S y) (B.act v (A.act w (zeroOperator S x))) =
      Borchers.pairing S (Borchers.orbit S (-Complex.log (1 - v * w)) y)
        (A.act w (B.act v (Borchers.orbit S (Complex.log (1 - v * w)) x))) := by
  have hl : Complex.log (1 - v * w) = (Real.log (1 - v * w) : ℝ) := by
    rw [Complex.ofReal_log hz.le]
    push_cast
    rfl
  have he := h.exchange v (-w) (by rwa [mul_neg, ← sub_eq_add_neg])
  rw [mul_neg, ← sub_eq_add_neg] at he
  have hx := DFunLike.congr_fun he (zeroOperator S x)
  change u v (turn J (u (-w)) _) = l _ (turn J (u (-w)) (u v (l _ _))) at hx
  rw [hl, ← Complex.ofReal_neg, Borchers.orbit_base, Borchers.orbit_base, hB, hA, hx, hA, hB,
    hS, ← hS _ (zeroOperator S x)]
  change ⟪polar S _, _⟫_ℂ = ⟪polar S _, _⟫_ℂ
  rw [polar_motion, hS]
  exact ((motion S (-Real.log (1 - v * w))).inner_map_map _ _).symm.trans (by
    rw [← motion_add, neg_add_cancel, motion_zero])

private noncomputable def leftForm (S : StandardSubspace E) (A B : TubeAxis E) (x y : E) (v w : ℂ) : ℂ :=
  Borchers.pairing S (zeroOperator S y) (B.act v (A.act w (zeroOperator S x)))

private noncomputable def rightForm (S : StandardSubspace E) (A B : TubeAxis E) (x y : E) (v w : ℂ) : ℂ :=
  Borchers.pairing S (Borchers.orbit S (-Complex.log (1 - v * w)) y)
    (A.act w (B.act v (Borchers.orbit S (Complex.log (1 - v * w)) x)))

private theorem first_step (h : Exchanges Ω J l u) (hS : ∀ t x, l t x = motion S t x)
    (hA : ∀ (t : ℝ) x, A.act t x = turn J (u (-t)) x) (hB : ∀ (t : ℝ) x, B.act t x = u t x)
    {w : ℝ} (hw : 0 < w) (x y : E) {v : ℂ} (hv : 0 < v.im) :
    leftForm S A B x y v w = rightForm S A B x y v w := by
  have hs (v : ℂ) (hv : 0 < v.im) : 1 - v * w ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    right
    simp only [sub_im, one_im, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add, zero_sub]
    exact neg_ne_zero.mpr (mul_pos hv hw).ne'
  have ht (t : ℝ) (ht : t < 1 / w) : 0 < 1 - t * w := by
    rw [sub_pos]
    exact (lt_div_iff₀ hw).mp ht
  have hc (t : ℝ) (hh : t < 1 / w) : ContinuousAt (fun v : ℂ => Complex.log (1 - v * w)) t := by
    refine (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).clog ?_
    rw [mem_slitPlane_iff]
    left
    have := ht t hh
    simpa using this
  have ho (z : E) := Borchers.orbit_differentiable S z
  refine unique_on_ray (F := fun v => leftForm S A B x y v w) (G := fun v => rightForm S A B x y v w)
    (b := 1 / w) ?_ ?_ (fun t _ => ?_) (fun t hh => ?_) (fun t hh => ?_) hv
  · exact (Borchers.pairing S _).differentiable.comp_differentiableOn (B.upper _).hol
  · have hl : DifferentiableOn ℂ (fun v : ℂ => Complex.log (1 - v * w)) {z : ℂ | 0 < z.im} :=
      (by fun_prop : DifferentiableOn ℂ (fun v : ℂ => 1 - v * w) _).clog hs
    have hq := moving_differentiable (V := B.act) (isOpen_lt continuous_const continuous_im)
      (fun z hz x => B.contract hz.le x) (fun x => (B.upper x).hol)
      ((ho x).comp_differentiableOn hl)
    exact ((Borchers.pairing S).differentiable.comp_differentiableOn
      ((ho y).comp_differentiableOn hl.neg)).clm_apply
        ((A.act w).differentiable.comp_differentiableOn hq)
  · exact ((Borchers.pairing S _).continuous.comp_continuousOn (B.upper _).cont) t
      (by simp : (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im})
  · have hm : (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
    have hq := moving_continuous (V := B.act) (D := {z : ℂ | 0 ≤ z.im}) (z := t)
      (f := fun v => Borchers.orbit S (Complex.log (1 - v * w)) x)
      (fun z hz x => B.contract hz x) ((B.upper _).cont _ hm)
      ((ho x).continuous.continuousAt.comp (hc t hh)).continuousWithinAt
    exact ((Borchers.pairing S).continuous.continuousAt.comp
      ((ho y).continuous.continuousAt.comp (hc t hh).neg)).continuousWithinAt.clm_apply
        ((A.act w).continuous.continuousAt.comp_continuousWithinAt hq)
  · exact real_exchange h hS hA hB (ht t hh) x y

private theorem second_step (h : Exchanges Ω J l u) (hS : ∀ t x, l t x = motion S t x)
    (hA : ∀ (t : ℝ) x, A.act t x = turn J (u (-t)) x) (hB : ∀ (t : ℝ) x, B.act t x = u t x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : E) :
    leftForm S A B x y (a * I) (b * I) = rightForm S A B x y (a * I) (b * I) := by
  have hi (z : ℂ) (hz : 0 ≤ z.im) : 0 ≤ (-z⁻¹).im := by
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_nonneg hz (normSq_nonneg z)
  have hj (z : ℂ) (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.mpr fun he => by rw [he, zero_im] at hz; exact hz.false)
  have hs (z : ℂ) (hz : 0 ≤ z.im) : 1 - a * I * -z⁻¹ ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    have := mul_nonneg ha.le (hi z hz)
    have he : (1 - a * I * -z⁻¹).re = 1 + a * (-z⁻¹).im := by
      simp only [sub_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, zero_mul, zero_sub, mul_im, add_zero, sub_neg_eq_add]
    rw [he]
    positivity
  have h0 (z : ℂ) (hz : 0 < z.im) : z ≠ 0 := fun he => by rw [he, zero_im] at hz; exact hz.false
  have ho (z : E) := Borchers.orbit_differentiable S z
  have hc (t : ℝ) (ht : t < 0) : ContinuousAt (fun z : ℂ => Complex.log (1 - a * I * -z⁻¹)) t := by
    have hz : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne
    exact (continuousAt_const.sub (continuousAt_const.mul (continuousAt_inv₀ hz).neg)).clog
      (hs t (by simp))
  have hv (z : E) (t : ℝ) (ht : t < 0) :
      ContinuousWithinAt (fun w : ℂ => A.act (-w⁻¹) z) {w : ℂ | 0 ≤ w.im} t := by
    have hz : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne
    have hm : (-(t : ℂ)⁻¹) ∈ {z : ℂ | 0 ≤ z.im} := hi t (by simp)
    exact ContinuousWithinAt.comp (f := fun w : ℂ => -w⁻¹) (g := fun w => A.act w z)
      (x := (t : ℂ)) (t := {z : ℂ | 0 ≤ z.im}) ((A.upper z).cont _ hm)
      (continuousAt_inv₀ hz).neg.continuousWithinAt (fun w hw => hi w hw)
  have hd (z : E) : DifferentiableOn ℂ (fun w : ℂ => A.act (-w⁻¹) z) {w : ℂ | 0 < w.im} :=
    (A.upper z).hol.comp (t := {w : ℂ | 0 < w.im})
      (fun w hw => (differentiableAt_inv (h0 w hw)).neg.differentiableWithinAt) (fun w hw => hj w hw)
  have he := unique_on_ray
    (F := fun z => leftForm S A B x y (a * I) (-z⁻¹)) (G := fun z => rightForm S A B x y (a * I) (-z⁻¹))
    (b := 0) (z := (b : ℂ)⁻¹ * I) ?_ ?_ (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) ?_
  · have hq : -((b : ℂ)⁻¹ * I)⁻¹ = b * I := by
      rw [mul_inv, inv_inv, inv_I, mul_neg, neg_neg]
    simpa only [hq] using he
  · exact ((Borchers.pairing S _).comp (B.act _)).differentiable.comp_differentiableOn (hd _)
  · have hl : DifferentiableOn ℂ (fun z : ℂ => Complex.log (1 - a * I * -z⁻¹)) {z : ℂ | 0 < z.im} := by
      refine DifferentiableOn.clog (fun z hz => ?_) fun z hz => hs z (le_of_lt hz)
      exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul
        (differentiableAt_inv (h0 z hz)).neg)).differentiableWithinAt
    have hq := moving_differentiable (V := fun z => A.act (-z⁻¹))
      (isOpen_lt continuous_const continuous_im) (fun z hz x => A.contract (hi z hz.le) x) hd
      ((B.act (a * I)).differentiable.comp_differentiableOn ((ho x).comp_differentiableOn hl))
    exact ((Borchers.pairing S).differentiable.comp_differentiableOn
      ((ho y).comp_differentiableOn hl.neg)).clm_apply hq
  · exact ((Borchers.pairing S _).comp (B.act _)).continuous.continuousAt.comp_continuousWithinAt
      (hv _ t ht)
  · have hq := moving_continuous (V := fun z => A.act (-z⁻¹)) (D := {z : ℂ | 0 ≤ z.im}) (z := t)
      (f := fun z => B.act (a * I) (Borchers.orbit S (Complex.log (1 - a * I * -z⁻¹)) x))
      (fun z hz x => A.contract (hi z hz) x) (hv _ t ht)
      ((B.act _).continuous.continuousAt.comp
        ((ho x).continuous.continuousAt.comp (hc t ht))).continuousWithinAt
    exact ((Borchers.pairing S).continuous.continuousAt.comp
      ((ho y).continuous.continuousAt.comp (hc t ht).neg)).continuousWithinAt.clm_apply hq
  · have hp : 0 < -t⁻¹ := neg_pos.mpr (inv_lt_zero.mpr ht)
    have hq := first_step h hS hA hB hp x y (v := a * I) (by simpa using ha)
    simpa only [ofReal_neg, ofReal_inv] using hq
  · rw [mul_I_im, ← ofReal_inv, ofReal_re]
    exact inv_pos.mpr hb

/-- The exchange of the two contraction semigroups. -/
theorem heat_exchange (h : Exchanges Ω J l u) (hS : ∀ t x, l t x = motion S t x)
    (hA : ∀ (t : ℝ) x, A.act t x = turn J (u (-t)) x) (hB : ∀ (t : ℝ) x, B.act t x = u t x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    B.act (a * I) (A.act (b * I) x) =
      l (Real.log (1 + a * b)) (A.act (b * I) (B.act (a * I) (l (Real.log (1 + a * b)) x))) := by
  have hp : (0 : ℝ) < 1 + a * b := by positivity
  have hz : (1 : ℂ) - a * I * (b * I) = (1 + a * b : ℝ) := by
    push_cast
    linear_combination (-(a : ℂ) * b) * I_mul_I
  have hl : Complex.log (1 - a * I * (b * I)) = (Real.log (1 + a * b) : ℝ) := by
    rw [hz, ofReal_log hp.le]
  let t := Real.log (1 + a * b)
  let U : E →L[ℂ] E := (l t).toContinuousLinearEquiv.toContinuousLinearMap
  have he : (B.act (a * I)).comp (A.act (b * I)) =
      U.comp ((A.act (b * I)).comp ((B.act (a * I)).comp U)) := by
    refine Borchers.smooth_ext S fun z _ => ?_
    refine Borchers.test_ext S fun y _ => ?_
    have hq := second_step h hS hA hB ha hb z y
    unfold leftForm rightForm at hq
    rw [hl, ← ofReal_neg, Borchers.orbit_base, Borchers.orbit_base] at hq
    change ⟪polar S _, _⟫_ℂ = ⟪polar S _, _⟫_ℂ at hq
    change ⟪polar S _, B.act (a * I) (A.act (b * I) (zeroOperator S z))⟫_ℂ =
      ⟪polar S _, l t (A.act (b * I) (B.act (a * I) (l t (zeroOperator S z))))⟫_ℂ
    rw [hq, polar_motion, hS, hS]
    refine ((motion S t).inner_map_map _ _).symm.trans ?_
    rw [← motion_add, add_neg_cancel, motion_zero]
  exact DFunLike.congr_fun he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
