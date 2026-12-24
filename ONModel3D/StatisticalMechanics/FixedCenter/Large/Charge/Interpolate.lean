module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Feature
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Logarithmic convexity of the largest value in an imaginary rotation and a
real potential, continuity/smooth-charge.md, lines 21–39, by the three lines
theorem. On a vertical line the mixed kernel is bounded by its value at the
real point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory Filter Complex.HadamardThreeLines
open scoped ComplexConjugate Topology

variable {Y A : Type*} [TopologicalSpace Y] [CompactSpace Y] [R1Space Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [Fintype A] {μ : Measure Y} [IsFiniteMeasure μ]

/-- A kernel multiplied by functions of its two variables. -/
def dress (p q : C(Y, ℂ)) (K : C(Y × Y, ℂ)) : C(Y × Y, ℂ) :=
  ⟨fun z => p z.1 * K z * q z.2, ((p.continuous.comp continuous_fst).mul K.continuous).mul
    (q.continuous.comp continuous_snd)⟩

theorem dot_dress (p q f g : C(Y, ℂ)) (K : C(Y × Y, ℂ)) :
    dot μ f (op μ (dress p q K) g) = dot μ (star p * f) (op μ K (q * g)) := by
  rw [dot_op, dot_op]
  refine integral_congr_ae (Eventually.of_forall fun x =>
    integral_congr_ae (Eventually.of_forall fun y => ?_))
  change conj (f x) * (p x * K (x, y) * q y) * g y = conj (conj (p x) * f x) * K (x, y) * (q y * g y)
  rw [map_mul, Complex.conj_conj]
  ring

/-- The positive exponential of half a real potential. -/
def halfWeight (V : C(Y, ℝ)) : C(Y, ℂ) :=
  ⟨fun y => (Real.exp (V y / 2) : ℂ), Complex.continuous_ofReal.comp (V.continuous.div_const 2).rexp⟩

/-- The transfer kernel with a real potential divided between its two ends. -/
def transfer (V : C(Y, ℝ)) (K : C(Y × Y, ℂ)) : C(Y × Y, ℂ) :=
  dress (halfWeight V) (halfWeight V) K

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem star_halfWeight (V : C(Y, ℝ)) : star (halfWeight V) = halfWeight V := by
  ext y
  exact Complex.conj_ofReal _

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem transfer_hermitian (V : C(Y, ℝ)) {K : C(Y × Y, ℂ)} (hK : Hermitian K) :
    Hermitian (transfer V K) := by
  intro x y
  change (Real.exp (V y / 2) : ℂ) * K (y, x) * (Real.exp (V x / 2) : ℂ) =
    conj ((Real.exp (V x / 2) : ℂ) * K (x, y) * (Real.exp (V y / 2) : ℂ))
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, hK x y]
  ring

theorem dot_transfer (V : C(Y, ℝ)) (K : C(Y × Y, ℂ)) (f g : C(Y, ℂ)) :
    dot μ f (op μ (transfer V K) g) = dot μ (halfWeight V * f) (op μ K (halfWeight V * g)) := by
  rw [transfer, dot_dress, star_halfWeight]

theorem transfer_positive (V : C(Y, ℝ)) {K : C(Y × Y, ℂ)} (hK : Hermitian K)
    (h : Positive μ (op μ K)) : Positive μ (op μ (transfer V K)) where
  symm := (transfer_hermitian V hK).dot_op_left
  nonneg f := by
    rw [dot_transfer]
    exact h.nonneg _

/-- The kernels which are interpolated: a holomorphic family of exponents whose
value is the mixed Gram kernel of conjugate parameters. -/
structure Family (F : ℂ → A → C(Y, ℂ)) : Prop where
  differentiable : Differentiable ℂ fun z => gram (F (conj z)) (F z)
  diagonal : ∀ z, gram (F z) (F z) = gram (F (z.re : ℂ)) (F (z.re : ℂ))

/-- A complex affine potential at both ends. -/
def affine (V W : C(Y, ℝ)) (z : ℂ) : C(Y × Y, ℂ) :=
  ⟨fun p => ((V p.1 + V p.2 : ℝ) : ℂ) / 2 + z * (((W p.1 + W p.2 : ℝ) : ℂ) / 2), by fun_prop⟩

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem affine_eq (V W : C(Y, ℝ)) (z : ℂ) : affine V W z = affine V W 0 + z • affine W 0 0 := by
  ext p
  change _ = ((V p.1 + V p.2 : ℝ) : ℂ) / 2 + 0 * (((W p.1 + W p.2 : ℝ) : ℂ) / 2) +
    z * (((W p.1 + W p.2 : ℝ) : ℂ) / 2 + 0 * (((0 + 0 : ℝ) : ℂ) / 2))
  change ((V p.1 + V p.2 : ℝ) : ℂ) / 2 + z * (((W p.1 + W p.2 : ℝ) : ℂ) / 2) = _
  ring

/-- The holomorphic family of transfer kernels. -/
def familyKernel (F : ℂ → A → C(Y, ℂ)) (V W : C(Y, ℝ)) (z : ℂ) : C(Y × Y, ℂ) :=
  expKernel (gram (F (conj z)) (F z) + affine V W z)

/-- One end of the potential at a complex parameter. -/
def endWeight (V W : C(Y, ℝ)) (z : ℂ) : C(Y, ℂ) :=
  ⟨fun y => Complex.exp ((V y : ℂ) / 2 + z * ((W y : ℂ) / 2)), by fun_prop⟩

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem familyKernel_eq (F : ℂ → A → C(Y, ℂ)) (V W : C(Y, ℝ)) (z : ℂ) :
    familyKernel F V W z =
      dress (endWeight V W z) (endWeight V W z) (expKernel (gram (F (conj z)) (F z))) := by
  ext p
  change Complex.exp (_ + (((V p.1 + V p.2 : ℝ) : ℂ) / 2 + z * (((W p.1 + W p.2 : ℝ) : ℂ) / 2))) =
    Complex.exp _ * Complex.exp _ * Complex.exp _
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem Family.differentiable_kernel {F : ℂ → A → C(Y, ℂ)} (h : Family F) (V W : C(Y, ℝ)) :
    Differentiable ℂ (familyKernel F V W) := by
  have h1 : Differentiable ℂ fun z => gram (F (conj z)) (F z) + affine V W z := by
    rw [funext fun z => congrArg (gram (F (conj z)) (F z) + ·) (affine_eq V W z)]
    have h3 : Differentiable ℂ fun z : ℂ => z • affine W 0 0 :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (affine W 0 0)).differentiable
    exact h.differentiable.add ((differentiable_const _).add h3)
  have h2 : familyKernel F V W = fun z =>
      NormedSpace.exp (gram (F (conj z)) (F z) + affine V W z) := funext fun z => expKernel_eq _
  rw [h2]
  exact fun z => (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z (h1 z)

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem norm_endWeight (V W : C(Y, ℝ)) (z : ℂ) (y : Y) :
    ‖endWeight V W z y‖ = Real.exp ((V + z.re • W) y / 2) := by
  change ‖Complex.exp ((V y : ℂ) / 2 + z * ((W y : ℂ) / 2))‖ = Real.exp ((V y + z.re * W y) / 2)
  rw [Complex.norm_exp]
  congr 1
  have h : (V y : ℂ) / 2 + z * ((W y : ℂ) / 2) = ((V y / 2 : ℝ) : ℂ) + z * ((W y / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal]
  ring

/-- A function of the same modulus carries the diagonal form of a complex end. -/
theorem weighted_form_le (V : C(Y, ℝ)) (K : C(Y × Y, ℂ)) (u f : C(Y, ℂ))
    (hu : ∀ y, ‖u y‖ = Real.exp (V y / 2) * ‖f y‖) :
    (dot μ u (op μ K u)).re ≤ top μ (transfer V K) * moment μ (op μ K) f 0 := by
  let g : C(Y, ℂ) := ⟨fun y => (Real.exp (-(V y / 2)) : ℂ) * u y,
    (Complex.continuous_ofReal.comp (V.continuous.div_const 2).neg.rexp).mul u.continuous⟩
  have hg : halfWeight V * g = u := by
    ext y
    change (Real.exp (V y / 2) : ℂ) * ((Real.exp (-(V y / 2)) : ℂ) * u y) = u y
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hb := (bounded_top (μ := μ) (transfer V K)).2 g
  rw [moment_one, dot_transfer, hg, moment_zero] at hb
  refine hb.trans_eq ?_
  rw [moment_zero]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change ‖(Real.exp (-(V y / 2)) : ℂ) * u y‖^2 = ‖f y‖^2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hu, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem Family.norm_form_le {F : ℂ → A → C(Y, ℂ)} (h : Family F) (V W : C(Y, ℝ)) (z : ℂ)
    (f : C(Y, ℂ)) :
    ‖dot μ f (op μ (familyKernel F V W z) f)‖ ≤
      top μ (transfer (V + z.re • W) (expKernel (gram (F (z.re : ℂ)) (F (z.re : ℂ))))) *
        moment μ (op μ (familyKernel F V W z)) f 0 := by
  let K := expKernel (gram (F (z.re : ℂ)) (F (z.re : ℂ)))
  let e := endWeight V W z
  let T := top μ (transfer (V + z.re • W) K)
  have hT : 0 ≤ T := top_nonneg _
  have hm : 0 ≤ moment μ (op μ (familyKernel F V W z)) f 0 := moment_zero_nonneg _ _
  have h1 : expKernel (gram (F (conj z)) (F (conj z))) = K := by
    rw [h.diagonal, Complex.conj_re]
  have h2 : expKernel (gram (F z) (F z)) = K := by rw [h.diagonal]
  have hs := feature_schwarz (μ := μ) (F (conj z)) (F z) (star e * f) (e * f)
  rw [← dot_dress, ← familyKernel_eq, h1, h2] at hs
  have hn (y : Y) : ‖(e * f) y‖ = Real.exp ((V + z.re • W) y / 2) * ‖f y‖ := by
    rw [ContinuousMap.mul_apply, norm_mul, norm_endWeight]
  have hn' (y : Y) : ‖(star e * f) y‖ = Real.exp ((V + z.re • W) y / 2) * ‖f y‖ := by
    rw [ContinuousMap.mul_apply, norm_mul, ContinuousMap.star_apply, norm_star, norm_endWeight]
  have ha := weighted_form_le (μ := μ) (V + z.re • W) K _ f hn'
  have hb := weighted_form_le (μ := μ) (V + z.re • W) K _ f hn
  have h0 : moment μ (op μ K) f 0 = moment μ (op μ (familyKernel F V W z)) f 0 := by
    rw [moment_zero, moment_zero]
  rw [h0] at ha hb
  have hp : 0 ≤ (dot μ (star e * f) (op μ K (star e * f))).re := by
    rw [← h1]
    exact (positive_gram _).nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg hT hm)
  exact hs.trans ((mul_le_mul ha hb (by
    rw [← h2]
    exact (positive_gram _).nonneg _) (mul_nonneg hT hm)).trans_eq (sq _).symm)

/-- The bounds at two real parameters interpolate geometrically. -/
theorem Family.top_le {F : ℂ → A → C(Y, ℂ)} (h : Family F) (V W : C(Y, ℝ)) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    top μ (transfer (V + x • W) (expKernel (gram (F (x : ℂ)) (F (x : ℂ))))) ≤
      (top μ (transfer V (expKernel (gram (F 0) (F 0)))))^(1 - x) *
        (top μ (transfer (V + W) (expKernel (gram (F 1) (F 1)))))^x := by
  let T := fun y : ℝ => top μ (transfer (V + y • W) (expKernel (gram (F (y : ℂ)) (F (y : ℂ)))))
  have hT (y : ℝ) : 0 ≤ T y := top_nonneg _
  have e0 : T 0 = top μ (transfer V (expKernel (gram (F 0) (F 0)))) := by
    unfold T
    rw [zero_smul, add_zero, Complex.ofReal_zero]
  have e1 : T 1 = top μ (transfer (V + W) (expKernel (gram (F 1) (F 1)))) := by
    unfold T
    rw [one_smul, Complex.ofReal_one]
  have hr (y : ℝ) : familyKernel F V W y =
      transfer (V + y • W) (expKernel (gram (F (y : ℂ)) (F (y : ℂ)))) := by
    rw [familyKernel_eq, Complex.conj_ofReal, transfer]
    have he : endWeight V W y = halfWeight (V + y • W) := by
      ext t
      change Complex.exp ((V t : ℂ) / 2 + y * ((W t : ℂ) / 2)) =
        ((Real.exp ((V t + y * W t) / 2) : ℝ) : ℂ)
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [he]
  rw [← e0, ← e1]
  refine Large.Charge.top_le ⟨mul_nonneg (Real.rpow_nonneg (hT 0) _) (Real.rpow_nonneg (hT 1) _),
    fun f => ?_⟩
  let m := ∫ y, ‖f y‖^2 ∂μ
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  let G : ℂ → ℂ := fun z => dot μ f (op μ (familyKernel F V W z) f)
  have hd : Differentiable ℂ G :=
    ((dotRight μ f).comp ((op μ).flip f)).differentiable.comp (h.differentiable_kernel V W)
  have hb (z : ℂ) : ‖G z‖ ≤ T z.re * m := by
    have := h.norm_form_le (μ := μ) V W z f
    rwa [moment_zero] at this
  have hc : Continuous fun y : ℝ => ‖familyKernel F V W (y : ℂ)‖ * μ.real Set.univ :=
    (((h.differentiable_kernel V W).continuous.comp Complex.continuous_ofReal).norm).mul
      continuous_const
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  have hB : BddAbove ((norm ∘ G) '' verticalClosedStrip 0 1) := by
    refine ⟨C * m, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (hb z).trans (mul_le_mul_of_nonneg_right ?_ hm)
    refine le_trans ?_ (hC ⟨z.re, hz, rfl⟩)
    change top μ _ ≤ _
    rw [← hr]
    exact Large.Charge.top_le (bounded_norm _)
  have hi := norm_le_interp_of_mem_verticalClosedStrip₀₁' G (z := (x : ℂ)) (a := T 0 * m)
    (b := T 1 * m) ⟨h0, h1⟩ hd.diffContOnCl hB
    (fun z hz => (hb z).trans_eq (congrArg (T · * m) (show z.re = 0 from hz)))
    (fun z hz => (hb z).trans_eq (congrArg (T · * m) (show z.re = 1 from hz)))
  rw [Complex.ofReal_re, Real.mul_rpow (hT 0) hm, Real.mul_rpow (hT 1) hm] at hi
  rw [moment_one, moment_zero, ← hr]
  refine (Complex.re_le_norm _).trans (hi.trans_eq ?_)
  rcases hm.eq_or_lt with he | hp
  · change _ = _ * m
    rw [← he]
    rcases h0.eq_or_lt with hx | hx
    · rw [← hx, sub_zero, Real.rpow_one, Real.rpow_one, mul_zero, mul_zero, zero_mul]
    · rw [Real.zero_rpow hx.ne', mul_zero, mul_zero, mul_zero]
  · change _ = _ * m
    have hs : m^(1-x) * m^x = m := by rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
    calc
      (T 0)^(1-x) * m^(1-x) * ((T 1)^x * m^x) =
          (T 0)^(1-x) * (T 1)^x * (m^(1-x) * m^x) := by ring
      _ = _ := by rw [hs]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
