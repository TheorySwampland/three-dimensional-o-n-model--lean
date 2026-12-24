module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Comparison
public import ONModel3D.StatisticalMechanics.PhaseDiagram.KernelSchwarz

/-! Two circle systems on the same graph, one with larger couplings than the
other. Their two-point functions are entries of one Gram matrix,
xy-threshold/field.md, equations (3) and (4). The sums and differences of the
two copies of the angles give a kernel with nonnegative coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature

open MeasureTheory PhaseDiagram
open PhaseDiagram.XY (Charge re im realTest imagTest angleWeight angleAverage product
  continuous_angleWeight)

variable {I E : Type} [Fintype I] [Fintype E] (q : E → Charge I) {A B : E → ℝ}

/-- The expectation of the real part of a character. -/
def reading (A : E → ℝ) (p : Charge I) : ℝ := angleAverage q A 1 (realTest p 1)

omit [Fintype I] [Fintype E] in
theorem integral_four {μ : Measure (I → Circle)} {f g u v : (I → Circle) → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hu : Integrable u μ) (hv : Integrable v μ) :
    ∫ x, (f x - g x - (u x - v x)) ∂μ =
      (∫ x, f x ∂μ) - (∫ x, g x ∂μ) - ((∫ x, u x ∂μ) - ∫ x, v x ∂μ) := by
  have h1 : Integrable (fun x => f x - g x) μ := hf.sub hg
  have h2 : Integrable (fun x => u x - v x) μ := hu.sub hv
  rw [integral_sub h1 h2, integral_sub hf hg, integral_sub hu hv]

theorem reading_mul (A : E → ℝ) (p : Charge I) :
    reading q A p * XY.partition q A 1 = ∫ x, re (p x) * angleWeight q A 1 x ∂product I := by
  rw [reading, angleAverage, div_mul_cancel₀ _ (XY.partition_pos q A 1).ne']
  simp [realTest]

theorem abs_reading_le (A : E → ℝ) (p : Charge I) : |reading q A p| ≤ 1 := by
  have hp := XY.partition_pos q A 1
  have hw : Integrable (angleWeight q A 1) (product I) :=
    (continuous_angleWeight q A 1).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← mul_le_mul_iff_of_pos_right hp, one_mul, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp,
    reading_mul]
  have h := norm_integral_le_of_norm_le (f := fun x => re (p x) * angleWeight q A 1 x) hw
    (ae_of_all _ fun x => ?_)
  · exact h
  have hx : 0 ≤ angleWeight q A 1 x := (Real.exp_pos _).le
  rw [norm_mul, Real.norm_of_nonneg hx]
  refine mul_le_of_le_one_left hx ?_
  exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)

theorem integral_imag (A : E → ℝ) (p : Charge I) :
    ∫ x, im (p x) * angleWeight q A 1 x ∂product I = 0 := by
  have h := integral_inv_eq_self (fun x => im (p x) * angleWeight q A 1 x) (product I)
  have hr (x : I → Circle) (r : Charge I) : re (r x⁻¹) = re (r x) := by
    rw [map_inv, re, Circle.coe_inv_eq_conj, Complex.conj_re, re]
  have hi (x : I → Circle) : im (p x⁻¹) = -im (p x) := by
    rw [map_inv, im, Circle.coe_inv_eq_conj, Complex.conj_im, im]
  simp only [angleWeight, Pi.one_apply, mul_one, hr, hi, neg_mul, integral_neg] at h ⊢
  linarith

theorem integral_split (F G : C(I → Circle, ℝ)) (A B : E → ℝ) :
    (∫ x, ∫ y, F x * G y * (angleWeight q A 1 x * angleWeight q B 1 y) ∂product I ∂product I) =
      (∫ x, F x * angleWeight q A 1 x ∂product I) *
        ∫ y, G y * angleWeight q B 1 y ∂product I := by
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only []
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

variable {q}

/-- The kernel of the sums and differences of the angles. -/
theorem kernel_eq (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e) (f g : C(I → Circle, ℝ))
    {H : (I → Circle) → (I → Circle) → ℝ} (hH : Continuous (Function.uncurry H))
    (he : ∀ a b, 2 * (f a * g b) = H (a/b) (a*b)) :
    2 * ReflectionKernel.integral (product I) 1 (XY.feature q A B 1) (XY.feature q A B 1) f g =
      ∫ x, ∫ y, H x y * (angleWeight q A 1 x * angleWeight q B 1 y) ∂product I ∂product I := by
  let K (z : (I → Circle) × (I → Circle)) : ℝ :=
    H z.1 z.2 * (angleWeight q A 1 z.1 * angleWeight q B 1 z.2)
  have hK : Continuous K := hH.mul (((continuous_angleWeight q A 1).comp continuous_fst).mul
    ((continuous_angleWeight q B 1).comp continuous_snd))
  refine Eq.trans ?_ (XY.integral_doubleAngles hK)
  rw [ReflectionKernel.integral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only []
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  have hw := XY.weight_pair q hB hA 1 a b
  rw [one_mul] at hw
  simp only [K, one_mul]
  rw [← he, ← hw]
  ring

theorem pair_self (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e) (p : Charge I) :
    2 * ReflectionKernel.integral (product I) 1 (XY.feature q A B 1) (XY.feature q A B 1)
        (imagTest p 1) (imagTest p 1) =
      (reading q A p - reading q B p) * (XY.partition q A 1 * XY.partition q B 1) := by
  rw [kernel_eq (H := fun x y => realTest p 1 x - realTest p 1 y) hB hA _ _
    (((realTest p 1).continuous.comp continuous_fst).sub
      ((realTest p 1).continuous.comp continuous_snd))
    fun a b => by
      have := XY.insertion_pair p 1 a b
      rw [mul_one] at this
      rw [this]
      ring]
  have := XY.paired_integral q A B 1 (realTest p 1) (realTest p 1)
  refine this.trans ?_
  have h1 := reading_mul q A p
  have h2 := reading_mul q B p
  simp only [realTest, ContinuousMap.coe_mk, mul_one]
  rw [← h1, ← h2]
  ring

theorem pair_cross (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e) (r s : Charge I) :
    2 * ReflectionKernel.integral (product I) 1 (XY.feature q A B 1) (XY.feature q A B 1)
        (imagTest (r*s) 1) (imagTest (s/r) 1) =
      (reading q A s * reading q B r - reading q A r * reading q B s) *
        (XY.partition q A 1 * XY.partition q B 1) := by
  let R (p : Charge I) : C(I → Circle, ℝ) := ⟨fun x => re (p x),
    XY.continuous_re.comp (map_continuous p)⟩
  let J (p : Charge I) : C(I → Circle, ℝ) := ⟨fun x => im (p x),
    XY.continuous_im.comp (map_continuous p)⟩
  have hc (F G : C(I → Circle, ℝ)) : Continuous
      (fun z : (I → Circle) × (I → Circle) => F z.1 * G z.2) :=
    (F.continuous.comp continuous_fst).mul (G.continuous.comp continuous_snd)
  rw [kernel_eq (H := fun x y => R s x * R r y - J s x * J r y -
      (R r x * R s y - J r x * J s y)) hB hA _ _
    (((hc _ _).sub (hc _ _)).sub ((hc _ _).sub (hc _ _))) fun a b => by
      have h1 : (r*s) a / (s/r) b = s (a/b) * r (a*b) := by
        change r a * s a / (s b / r b) = _
        rw [map_div, map_mul]
        simp only [div_eq_mul_inv, mul_inv, inv_inv]
        ac_rfl
      have h2 : (r*s) a * (s/r) b = r (a/b) * s (a*b) := by
        change r a * s a * (s b / r b) = _
        rw [map_div, map_mul]
        simp only [div_eq_mul_inv]
        ac_rfl
      have h3 := XY.real_div ((r*s) a) ((s/r) b)
      have h4 := XY.real_mul ((r*s) a) ((s/r) b)
      rw [h1, XY.real_mul] at h3
      rw [h2, XY.real_mul] at h4
      simp only [imagTest, ContinuousMap.coe_mk, mul_one, R, J]
      linarith]
  have hi (F G : C(I → Circle, ℝ)) (x : I → Circle) : Integrable
      (fun y => F x * G y * (angleWeight q A 1 x * angleWeight q B 1 y)) (product I) :=
    ((continuous_const.mul G.continuous).mul
      (continuous_const.mul (continuous_angleWeight q B 1))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have ho (F G : C(I → Circle, ℝ)) : Integrable (fun x => ∫ y, F x * G y *
      (angleWeight q A 1 x * angleWeight q B 1 y) ∂product I) (product I) := by
    have he (x : I → Circle) : (∫ y, F x * G y * (angleWeight q A 1 x * angleWeight q B 1 y)
        ∂product I) = F x * angleWeight q A 1 x * ∫ y, G y * angleWeight q B 1 y ∂product I := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
    simp only [he]
    exact ((F.continuous.mul (continuous_angleWeight q A 1)).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [sub_mul]
  have h5 (x : I → Circle) :
      (∫ y, (R s x * R r y * (angleWeight q A 1 x * angleWeight q B 1 y) -
        J s x * J r y * (angleWeight q A 1 x * angleWeight q B 1 y) -
          (R r x * R s y * (angleWeight q A 1 x * angleWeight q B 1 y) -
            J r x * J s y * (angleWeight q A 1 x * angleWeight q B 1 y))) ∂product I) =
        (∫ y, R s x * R r y * (angleWeight q A 1 x * angleWeight q B 1 y) ∂product I) -
          (∫ y, J s x * J r y * (angleWeight q A 1 x * angleWeight q B 1 y) ∂product I) -
            ((∫ y, R r x * R s y * (angleWeight q A 1 x * angleWeight q B 1 y) ∂product I) -
              ∫ y, J r x * J s y * (angleWeight q A 1 x * angleWeight q B 1 y) ∂product I) := by
    exact integral_four (hi (R s) (R r) x) (hi (J s) (J r) x) (hi (R r) (R s) x)
      (hi (J r) (J s) x)
  simp only [h5]
  rw [integral_four (ho (R s) (R r)) (ho (J s) (J r)) (ho (R r) (R s)) (ho (J r) (J s)),
    integral_split, integral_split, integral_split, integral_split]
  have hr (C : E → ℝ) (p : Charge I) : (∫ x, R p x * angleWeight q C 1 x ∂product I) =
      reading q C p * XY.partition q C 1 := (reading_mul q C p).symm
  have hz (C : E → ℝ) (p : Charge I) : (∫ x, J p x * angleWeight q C 1 x ∂product I) = 0 :=
    integral_imag q C p
  rw [hr, hr, hr, hr, hz, hz, hz, hz]
  ring

/-- The increase of one two-point function controls the products across the
two systems. -/
theorem gram_le (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e) (r s : Charge I) :
    (reading q A s * reading q B r - reading q A r * reading q B s)^2 ≤
      2 * (reading q A (r*s) - reading q B (r*s)) := by
  have h := ReflectionKernel.integral_sq_le (product I) zero_le_one (XY.feature q A B 1)
    (imagTest (r*s) 1) (imagTest (s/r) 1)
  have h1 := pair_cross (q := q) hB hA r s
  have h2 := pair_self (q := q) hB hA (r*s)
  have h3 := pair_self (q := q) hB hA (s/r)
  have hn := ReflectionKernel.integral_nonneg (product I) zero_le_one (XY.feature q A B 1)
    (imagTest (r*s) 1)
  let P := XY.partition q A 1 * XY.partition q B 1
  have hP : 0 < P := mul_pos (XY.partition_pos q A 1) (XY.partition_pos q B 1)
  have hu : reading q A (s/r) - reading q B (s/r) ≤ 2 := by
    linarith [(abs_le.mp (abs_reading_le q A (s/r))).2, (abs_le.mp (abs_reading_le q B (s/r))).1]
  have hd : 0 ≤ reading q A (r*s) - reading q B (r*s) := by
    have : 0 ≤ (reading q A (r*s) - reading q B (r*s)) * P := h2 ▸ mul_nonneg zero_le_two hn
    exact nonneg_of_mul_nonneg_left this hP
  have h4 : ((reading q A s * reading q B r - reading q A r * reading q B s) * P)^2 ≤
      ((reading q A (r*s) - reading q B (r*s)) * P) *
        ((reading q A (s/r) - reading q B (s/r)) * P) := by
    rw [← h1, ← h2, ← h3]
    linarith
  refine le_of_mul_le_mul_right ?_ (pow_pos hP 2)
  calc
    _ = ((reading q A s * reading q B r - reading q A r * reading q B s) * P)^2 := by ring
    _ ≤ _ := h4
    _ = (reading q A (r*s) - reading q B (r*s)) *
        (reading q A (s/r) - reading q B (s/r)) * P^2 := by ring
    _ ≤ (reading q A (r*s) - reading q B (r*s)) * 2 * P^2 := by gcongr
    _ = _ := by ring

theorem reading_mono (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e) (p : Charge I) :
    reading q B p ≤ reading q A p := XY.comparison q hB hA 1 p 1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature
end
