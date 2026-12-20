module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Contour
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Fourier
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Transform
import Mathlib.Tactic.Ring

/-! Inversion and decay on one strip in ising-ii/prism/sampling.md,
lines 39–51. Only the closed strip on which we move the contour is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Complex

def inverseLine (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  fourier (fun y : ℝ => f (y * I)) t / (2 * (Real.pi : ℂ))

variable {r C x s : ℝ} {f : ℂ → ℂ}

private theorem continuous_line
    (hd : ∀ z : ℂ, |z.re| ≤ r → DifferentiableAt ℂ f z) (hx : |x| ≤ r) :
    Continuous (fun y : ℝ => f (x + y * I)) := by
  have hl : Continuous (fun y : ℝ => (x : ℂ) + y * I) :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  exact continuous_iff_continuousAt.mpr fun y =>
    (hd (x + y * I) (by simpa using hx)).continuousAt.comp
      (f := fun y : ℝ => (x : ℂ) + y * I) hl.continuousAt

private theorem line_bound
    (hb : ∀ z : ℂ, |z.re| ≤ r → ‖f z‖ ≤ C / (1 + z.im^2)) (hx : |x| ≤ r) (y : ℝ) :
    ‖f (x + y * I)‖ ≤ C / (1 + y^2) := by
  simpa using hb (x + y * I) (by simpa using hx)

theorem integrable_strip_line
    (hd : ∀ z : ℂ, |z.re| ≤ r → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, |z.re| ≤ r → ‖f z‖ ≤ C / (1 + z.im^2)) (hx : |x| ≤ r) :
    Integrable (fun y : ℝ => f (x + y * I)) :=
  (integrable_inv_one_add_sq.const_mul C).mono' (continuous_line hd hx).aestronglyMeasurable
    (ae_of_all _ fun y => (line_bound hb hx y).trans_eq (div_eq_mul_inv _ _))

theorem continuous_inverseLine (hr : 0 < r)
    (hd : ∀ z : ℂ, |z.re| ≤ r → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, |z.re| ≤ r → ‖f z‖ ≤ C / (1 + z.im^2)) :
    Continuous (inverseLine f) := by
  have hi : Integrable (fun y : ℝ => f (y * I)) := by
    simpa using integrable_strip_line hd hb (x := 0) (by simpa using hr.le)
  exact (continuous_fourier hi).div_const _

private theorem shifted_fourier (f : ℂ → ℂ) (x t : ℝ) :
    (∫ y : ℝ, exp (-((x : ℂ) + y * I) * t) * f (x + y * I)) =
      fourier (fun y : ℝ => f (x + y * I)) t * (Real.exp (-x * t) : ℂ) := by
  rw [fourier, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ofReal_exp, ofReal_mul, ofReal_neg, mul_right_comm _ (f _), ← exp_add]
  congr 2
  ring

theorem inverseLine_shift
    (hd : ∀ z : ℂ, |z.re| ≤ r → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, |z.re| ≤ r → ‖f z‖ ≤ C / (1 + z.im^2)) (hx : |x| ≤ r) (t : ℝ) :
    inverseLine f t =
      fourier (fun y : ℝ => f (x + y * I)) t / (2 * (Real.pi : ℂ)) * (Real.exp (-x * t) : ℂ) := by
  let g (z : ℂ) := exp (-z * t) * f z
  have hstrip {u : ℝ} (hu : u ∈ Set.uIcc 0 x) : |u| ≤ r := by
    have hr := (abs_nonneg x).trans hx
    exact abs_le.mpr (Set.uIcc_subset_Icc
      (show (0 : ℝ) ∈ Set.Icc (-r) r from ⟨neg_nonpos.mpr hr, hr⟩) (abs_le.mp hx) hu)
  have hg (z : ℂ) (hz : z.re ∈ Set.uIcc 0 x) : DifferentiableAt ℂ g z :=
    (((differentiableAt_id.neg).mul_const (t : ℂ)).cexp).mul (hd _ (hstrip hz))
  have hbound (u : ℝ) (hu : u ∈ Set.uIcc 0 x) (y : ℝ) :
      ‖g (u + y * I)‖ ≤ Real.exp (r * |t|) * C / (1 + y^2) := by
    have he : -u * t ≤ r * |t| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right (hstrip hu) (abs_nonneg _)
    unfold g
    rw [norm_mul, norm_exp, mul_div_assoc]
    refine mul_le_mul ?_ (line_bound hb (hstrip hu) y) (norm_nonneg _) (Real.exp_pos _).le
    simpa using Real.exp_le_exp.mpr he
  have he := vertical_shift hg hbound
  unfold g at he
  rw [shifted_fourier, shifted_fourier] at he
  simp only [ofReal_zero, zero_add, neg_zero, zero_mul, Real.exp_zero, ofReal_one, mul_one] at he
  rw [inverseLine, he, mul_div_right_comm]

private theorem norm_fourier_line_le
    (hb : ∀ z : ℂ, |z.re| ≤ r → ‖f z‖ ≤ C / (1 + z.im^2)) (hx : |x| ≤ r) (t : ℝ) :
    ‖fourier (fun y : ℝ => f (x + y * I)) t / (2 * (Real.pi : ℂ))‖ ≤ C := by
  have hc : 0 ≤ C := by
    have h := (norm_nonneg _).trans (line_bound hb hx 0)
    simpa using h
  have hi : ‖fourier (fun y : ℝ => f (x + y * I)) t‖ ≤ C * Real.pi := by
    unfold fourier
    refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C)
      (ae_of_all _ fun y => ?_)).trans_eq ?_
    · simp only [norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero, one_mul]
      exact (line_bound hb hx y).trans_eq (div_eq_mul_inv _ _)
    · rw [integral_const_mul, integral_univ_inv_one_add_sq]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    norm_ofNat, div_le_iff₀ (by positivity)]
  exact hi.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left Real.pi_pos.le one_le_two) hc)

theorem norm_inverseLine_le (hr : 0 < r)
    (hd : ∀ z : ℂ, |z.re| ≤ r → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, |z.re| ≤ r → ‖f z‖ ≤ C / (1 + z.im^2)) (t : ℝ) :
    ‖inverseLine f t‖ ≤ C * Real.exp (-r * |t|) := by
  obtain ⟨x, hx, he⟩ : ∃ x : ℝ, |x| ≤ r ∧ -x * t = -r * |t| := by
    rcases le_total 0 t with ht | ht
    · exact ⟨r, (abs_of_pos hr).le, by rw [abs_of_nonneg ht]⟩
    · exact ⟨-r, by rw [abs_neg, abs_of_pos hr], by rw [abs_of_nonpos ht, neg_neg, neg_mul_neg]⟩
  rw [inverseLine_shift hd hb hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), he]
  exact mul_le_mul_of_nonneg_right (norm_fourier_line_le hb hx t) (Real.exp_pos _).le

private theorem integrable_decay {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ => Real.exp (-d * |t|)) := by
  rw [← integrableOn_univ, ← (Set.Iic_union_Ioi : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ)]
  apply IntegrableOn.union
  · refine (integrableOn_exp_mul_Iic hd 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    simp only [abs_of_nonpos (show t ≤ 0 from ht), neg_mul_neg]
  · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp only [abs_of_pos (show 0 < t from ht)]

theorem integrable_inverseLine_exp (hr : 0 < r)
    (hd : ∀ z : ℂ, |z.re| ≤ r → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, |z.re| ≤ r → ‖f z‖ ≤ C / (1 + z.im^2)) (hs : s < r) :
    Integrable (fun t : ℝ => Real.exp (s * |t|) * ‖inverseLine f t‖) := by
  have hc : Continuous (fun t : ℝ => Real.exp (s * |t|) * ‖inverseLine f t‖) :=
    (continuous_const.mul continuous_id.abs).rexp.mul (continuous_inverseLine hr hd hb).norm
  refine ((integrable_decay (sub_pos.mpr hs)).const_mul C).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (norm_inverseLine_le hr hd hb t) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, ← add_mul, neg_sub, sub_eq_add_neg]

theorem laplace_inverseLine (hr : 0 < r)
    (hd : ∀ z : ℂ, |z.re| ≤ r → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, |z.re| ≤ r → ‖f z‖ ≤ C / (1 + z.im^2)) (hx : |x| < r) :
    laplace (inverseLine f) x = f x := by
  let g (y : ℝ) := f (x + y * I)
  let K := 2 * (Real.pi : ℂ)
  have hK : K ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')
  have he (t : ℝ) : exp ((x : ℂ) * t) * inverseLine f t = fourier g t / K := by
    rw [inverseLine_shift hd hb hx.le, mul_left_comm, ofReal_exp, ofReal_mul, ofReal_neg,
      ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one]
  have hi : Integrable (fun t : ℝ => exp ((x : ℂ) * t) * inverseLine f t) :=
    integrable_laplace_of_le (continuous_inverseLine hr hd hb).measurable
      (integrable_inverseLine_exp hr hd hb hx) le_rfl
  have hg : Integrable (fourier g) := by
    refine (hi.mul_const K).congr (ae_of_all _ fun t => ?_)
    exact (congrArg (· * K) (he t)).trans (div_mul_cancel₀ _ hK)
  have hinv := fourier_inversion (f := g) (continuous_line hd hx.le)
    (integrable_strip_line hd hb hx.le) hg 0
  simp only [ofReal_zero, mul_zero, exp_zero, one_mul] at hinv
  change (∫ t, fourier g t) = K * g 0 at hinv
  unfold laplace
  simp_rw [he]
  rw [integral_div, hinv, mul_div_cancel_left₀ _ hK]
  simp [g]

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
end
