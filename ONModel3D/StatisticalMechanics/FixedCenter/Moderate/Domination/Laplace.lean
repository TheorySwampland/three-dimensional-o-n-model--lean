module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Mixture
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Scalar

/-! Domination of the differences of a mixture of exponentials, with a constant which
does not depend on the mixture, section 2 of research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {S : Type} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
  {β : ℝ} {T : S → SpinSpace N}

/-- The constant of the domination of a mixture. -/
def mixtureScale (β : ℝ) : ℝ := Real.exp (2 + β⁻¹)

/-- The feature with the label `b`. -/
def mixtureFeature (ρ : Measure S) (β : ℝ) (T : S → SpinSpace N) (b : ℝ) (x : Spin N)
    (g : Fin N → ℝ) : ℝ :=
  Real.exp (-(mixtureScale β * b ^ 2 / 2)) *
    ((1 - b / 2 * laplace ρ T x) * wave (√β • x.val) g + b / 2 * blend ρ β T x g)

variable (hT : ∀ t, ‖T t‖ ≤ 1)

omit [IsProbabilityMeasure ρ] in
theorem laplace_nonneg (x : Spin N) : 0 ≤ laplace ρ T x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

include hT in
theorem laplace_le (x : Spin N) : laplace ρ T x ≤ Real.exp 1 :=
  integral_le_const ρ (fun _ => (Real.exp_pos _).le) fun t =>
    Real.exp_le_exp.mpr (inner_le_one hT x t)

theorem exp_one_sq_le (hβ : 0 < β) : Real.exp 1 ^ 2 ≤ mixtureScale β := by
  rw [mixtureScale, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have := inv_pos.mpr hβ
  push_cast
  linarith

theorem measurable_laplace (hm : Measurable T) : Measurable (laplace (N := N) ρ T) := by
  have h : Measurable fun p : Spin N × S => Real.exp ⟪p.1.val, T p.2⟫_ℝ :=
    ((continuous_subtypeVal.measurable.comp measurable_fst).inner
      (hm.comp measurable_snd)).exp
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_mixtureFeature (hm : Measurable T) (b : ℝ) :
    Measurable (Function.uncurry (mixtureFeature (N := N) ρ β T b)) := by
  have h1 : Measurable fun p : Spin N × (Fin N → ℝ) => laplace ρ T p.1 :=
    (measurable_laplace hm).comp measurable_fst
  have h2 : Measurable fun p : Spin N × (Fin N → ℝ) => wave (√β • p.1.val) p.2 :=
    measurable_wave_comp ((continuous_subtypeVal.const_smul √β).measurable.comp measurable_fst)
      measurable_snd
  have h3 : Measurable fun p : Spin N × (Fin N → ℝ) => blend ρ β T p.1 p.2 :=
    measurable_blend ρ hm
  exact (((measurable_const.sub (h1.const_mul (b / 2))).mul h2).add
    (h3.const_mul (b / 2))).const_mul _

include hT in
theorem abs_mixtureFeature_le (b : ℝ) (x : Spin N) (g : Fin N → ℝ) :
    |mixtureFeature ρ β T b x g| ≤
      (1 + |b| / 2 * Real.exp 1) * tower √β g + |b| / 2 * tower (reach β) g := by
  have h1 : |1 - b / 2 * laplace ρ T x| ≤ 1 + |b| / 2 * Real.exp 1 := by
    refine (abs_sub _ _).trans (add_le_add (abs_one).le ?_)
    rw [abs_mul, abs_div, abs_two, abs_of_nonneg (laplace_nonneg x)]
    exact mul_le_mul_of_nonneg_left (laplace_le hT x) (by positivity)
  have h2 : wave (√β • x.val) g ≤ tower √β g := wave_le (by
    rw [norm_smul, show ‖x.val‖ = 1 by simp, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg β)]) g
  have h3 := blend_le (β := β) hT ρ x g
  have h4 : Real.exp (-(mixtureScale β * b ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg (Real.exp_pos (2 + β⁻¹)).le (sq_nonneg b)
    unfold mixtureScale
    linarith)
  rw [mixtureFeature, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) h4).trans ((abs_add_le _ _).trans
    (add_le_add ?_ ?_))
  · rw [abs_mul, abs_of_pos (wave_pos _ _)]
    exact mul_le_mul h1 h2 (wave_pos _ _).le (by positivity)
  · rw [abs_mul, abs_div, abs_two, abs_of_nonneg (blend_nonneg ρ x g)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

theorem integrable_of_tower {G H : (Fin N → ℝ) → ℝ} (hG : Measurable G) (hH : Measurable H)
    {r s : ℝ} (hr : ∀ g, |G g| ≤ tower r g) (hs : ∀ g, |H g| ≤ tower s g) :
    Integrable (fun g => G g * H g) (noise N) := by
  refine ((memLp_tower r).integrable_mul (memLp_tower s)).mono'
    (hG.mul hH).aestronglyMeasurable (.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hr g) (hs g) (abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

theorem integral_add_four {G : Type} [MeasurableSpace G] {μ : Measure G} {a b c d : G → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) :
    ∫ g, (a g + b g + c g + d g) ∂μ = ∫ g, a g ∂μ + ∫ g, b g ∂μ + ∫ g, c g ∂μ + ∫ g, d g ∂μ := by
  have h1 := integral_add ha hb
  have h2 := integral_add (ha.add hb) hc
  have h3 := integral_add ((ha.add hb).add hc) hd
  simp only [Pi.add_apply] at h1 h2 h3
  rw [h3, h2, h1]

include hT in
/-- The pairing of two features. -/
theorem kernel_mixture (hβ : 0 < β) (hm : Measurable T) (p q : ℝ) (x y : Spin N) :
    kernel (noise N) (mixtureFeature ρ β T) p q x y =
      Real.exp (-(mixtureScale β * (p ^ 2 + q ^ 2) / 2)) *
        ((1 + (q - p) / 2 * (laplace ρ T x - laplace ρ T y) + p * q / 4 *
          (laplace ρ T x * laplace ρ T y - laplace ρ T x ^ 2 - laplace ρ T y ^ 2)) * link β x y +
          p * q / 4 * ∫ g, blend ρ β T x g * blend ρ β T y g ∂noise N) := by
  have hw (x : Spin N) (g : Fin N → ℝ) : |wave (√β • x.val) g| ≤ tower ‖√β • x.val‖ g := by
    rw [abs_of_pos (wave_pos _ _)]
    exact wave_le le_rfl g
  have hb (x : Spin N) (g : Fin N → ℝ) : |blend ρ β T x g| ≤ tower (reach β) g := by
    rw [abs_of_nonneg (blend_nonneg ρ x g)]
    exact blend_le hT ρ x g
  have hc (x : Spin N) : Measurable (blend ρ β T x) :=
    (measurable_blend ρ (β := β) hm).of_uncurry_left
  have hww : ∫ g, wave (√β • x.val) g * wave (√β • y.val) g ∂noise N = link β x y := by
    rw [integral_wave, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc,
      Real.mul_self_sqrt hβ.le, link]
  have hwb : ∫ g, wave (√β • x.val) g * blend ρ β T y g ∂noise N = laplace ρ T x * link β x y := by
    simp only [mul_comm (wave _ _)]
    rw [blend_wave hT ρ hm hβ, link, link, real_inner_comm]
  have h1 := (integrable_wave (√β • x.val) (√β • y.val)).const_mul
    ((1 - p / 2 * laplace ρ T x) * (1 - q / 2 * laplace ρ T y))
  have h2 := (integrable_of_tower (measurable_wave _) (hc y) (hw x) (hb y)).const_mul
    ((1 - p / 2 * laplace ρ T x) * (q / 2))
  have h3 := (integrable_of_tower (hc x) (measurable_wave _) (hb x) (hw y)).const_mul
    (p / 2 * (1 - q / 2 * laplace ρ T y))
  have h4 := (integrable_of_tower (hc x) (hc y) (hb x) (hb y)).const_mul (p / 2 * (q / 2))
  have he (g : Fin N → ℝ) : mixtureFeature ρ β T p x g * mixtureFeature ρ β T q y g =
      Real.exp (-(mixtureScale β * (p ^ 2 + q ^ 2) / 2)) *
        ((1 - p / 2 * laplace ρ T x) * (1 - q / 2 * laplace ρ T y) *
            (wave (√β • x.val) g * wave (√β • y.val) g) +
          (1 - p / 2 * laplace ρ T x) * (q / 2) * (wave (√β • x.val) g * blend ρ β T y g) +
          p / 2 * (1 - q / 2 * laplace ρ T y) * (blend ρ β T x g * wave (√β • y.val) g) +
          p / 2 * (q / 2) * (blend ρ β T x g * blend ρ β T y g)) := by
    rw [show -(mixtureScale β * (p ^ 2 + q ^ 2) / 2) =
      -(mixtureScale β * p ^ 2 / 2) + -(mixtureScale β * q ^ 2 / 2) by ring, Real.exp_add]
    unfold mixtureFeature
    ring
  simp only [kernel, he]
  rw [integral_const_mul, integral_add_four h1 h2 h3 h4, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, hww, hwb, blend_wave hT ρ hm hβ]
  ring

include hT in
/-- The constant depends only on the inverse temperature. -/
theorem dominated_laplace (hβ : 0 < β) (hm : Measurable T) :
    Dominated β (laplace (N := N) ρ T) (17 * mixtureScale β) := by
  set κ := mixtureScale β
  have hκ : Real.exp 1 ^ 2 ≤ κ := exp_one_sq_le hβ
  have hκ0 : 0 ≤ κ := (Real.exp_pos _).le
  have hf (x : Spin N) := laplace_nonneg (ρ := ρ) (T := T) x
  have hfA (x : Spin N) := laplace_le (ρ := ρ) hT x
  have hr (x y : Spin N) : ∃ m, 0 ≤ m ∧ m ≤ κ ∧
      ∫ g, blend ρ β T x g * blend ρ β T y g ∂noise N = m * link β x y := by
    have hl := link_pos β x y
    refine ⟨(∫ g, blend ρ β T x g * blend ρ β T y g ∂noise N) / link β x y,
      div_nonneg (blend_blend_nonneg ρ x y) hl.le, ?_, (div_mul_cancel₀ _ hl.ne').symm⟩
    rw [div_le_iff₀ hl]
    exact blend_blend_le hT ρ hm hβ x y
  let L := {b : ℝ // 32 * κ * b ^ 2 ≤ 1}
  have hev (b : L) (x y : Spin N) : ∃ m, 0 ≤ m ∧ m ≤ κ ∧
      kernel (noise N) (fun b : L => mixtureFeature ρ β T b.val) b b x y =
        Real.exp (-(κ * b.val ^ 2)) * (1 + b.val ^ 2 / 4 * (laplace ρ T x * laplace ρ T y -
          laplace ρ T x ^ 2 - laplace ρ T y ^ 2) + b.val ^ 2 / 4 * m) * link β x y := by
    obtain ⟨m, h1, h2, h3⟩ := hr x y
    refine ⟨m, h1, h2, (kernel_mixture hT hβ hm b.val b.val x y).trans ?_⟩
    rw [h3, show mixtureScale β * (b.val ^ 2 + b.val ^ 2) / 2 = κ * b.val ^ 2 by
      change κ * _ / 2 = _
      ring]
    ring
  refine dominated_of_feature (γ := noise N) (φ := fun b : L => mixtureFeature ρ β T b.val)
    (fun b => measurable_mixtureFeature hm b.val) (fun b => ⟨fun g =>
      (1 + |b.val| / 2 * Real.exp 1) * tower √β g + |b.val| / 2 * tower (reach β) g, ?_, ?_,
      abs_mixtureFeature_le hT b.val⟩) (fun b x y => ?_) (fun b x y => ?_) fun b => ?_
  · exact (((continuous_tower _).const_mul _).add ((continuous_tower _).const_mul _)).measurable
  · exact ((memLp_tower _).const_mul _).add ((memLp_tower _).const_mul _)
  · obtain ⟨m, h1, h2, h3⟩ := hev b x y
    rw [h3]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (even_nonneg hκ (hf x) (hfA x) (hf y) (hfA y) h1 b.property)) (link_pos β x y).le
  · obtain ⟨m, h1, h2, h3⟩ := hev b x y
    rw [h3]
    refine mul_le_of_le_one_left (link_pos β x y).le ?_
    refine (mul_le_mul_of_nonneg_left (even_le h2 hκ0) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · by_cases hb : 32 * κ * b ^ 2 ≤ 1
    · refine ⟨⟨-b, by rwa [neg_sq]⟩, ⟨b, hb⟩, fun x y => ?_⟩
      obtain ⟨m, h1, h2, h3⟩ := hr x y
      have h4 := kernel_mixture (ρ := ρ) hT hβ hm (-b) b x y
      rw [h3, show mixtureScale β * ((-b) ^ 2 + b ^ 2) / 2 = κ * b ^ 2 by
        change κ * _ / 2 = _
        ring] at h4
      have h5 := exp_le_odd hκ (hf x) (hfA x) (hf y) (hfA y) h2 hb
      have h6 : Real.exp (4 * κ * b ^ 2) ≤
          Real.exp (17 * κ * b ^ 2) * Real.exp (-(κ * b ^ 2)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_nonneg hκ0 (sq_nonneg b)]
      change _ ≤ _ * kernel (noise N) (mixtureFeature ρ β T) (-b) b x y
      rw [h4]
      have h7 := (Real.exp_pos (b * (laplace ρ T x - laplace ρ T y))).trans_le h5
      have h8 := (pos_iff_pos_of_mul_pos h7).mp (Real.exp_pos _)
      refine (mul_le_mul_of_nonneg_right (h5.trans (mul_le_mul_of_nonneg_right h6 h8.le))
        (link_pos β x y).le).trans_eq ?_
      ring
    · refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, fun x y => ?_⟩
      change _ ≤ _ * kernel (noise N) (mixtureFeature ρ β T) 0 0 x y
      rw [kernel_mixture (ρ := ρ) hT hβ hm]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
        zero_div, neg_zero, Real.exp_zero, sub_zero, zero_mul, one_mul]
      exact mul_le_mul_of_nonneg_right (exp_le_large hκ (hf x) (hfA x) (hf y) (hfA y)
        (not_le.mp hb)) (link_pos β x y).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
