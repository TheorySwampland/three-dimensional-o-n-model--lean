module

public import Mathlib.MeasureTheory.Measure.Tilted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Interpolate.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! Real interpolation for a weighted exponential integral. The
quadratic error is small even when the weight has a large vacuum
norm, provided a longer real segment admits a Lipschitz bound. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Interpolate

open MeasureTheory Real Set

variable {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X Y : Ξ → ℝ} {C L t r B : ℝ}

def numerator (P : Measure Ξ) (X Y : Ξ → ℝ) (t : ℝ) :=
  ∫ w, Y w * exp (t*X w) ∂P

def coeff (P : Measure Ξ) (X Y : Ξ → ℝ) (j : ℕ) :=
  ∫ w, Y w * (X w ^ j / j.factorial) ∂P

def error (C r L : ℝ) := remainder 8 r L * (C*3)

def mixed (P : Measure Ξ) (X Y : Ξ → ℝ) (L C : ℝ) : Prop :=
  Moment P L X ∧ AEStronglyMeasurable Y P ∧
    Integrable (fun w => |Y w| * exp (2*L*|X w|)) P ∧
    (∫ w, |Y w| * exp (2*L*|X w|) ∂P) ≤ C*3

theorem Moment.mixed (h : Moment P L X) (hC : 0 < C)
    (hm : AEStronglyMeasurable Y P) (hi : Integrable (fun w => Y w^2) P)
    (hb : (∫ w, Y w^2 ∂P) ≤ C^2) : Interpolate.mixed P X Y L C :=
  ⟨h,hm,h.product hC hm hi hb⟩

theorem mixed.monomial (h : mixed P X Y L C) (j : ℕ) :
    Integrable (fun w => Y w * (X w^j / j.factorial)) P := by
  refine h.2.2.1.mono' (h.2.1.mul ((h.1.measurable.aemeasurable.pow_const j).div_const (j.factorial : ℝ)).aestronglyMeasurable) (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg j.factorial : 0 ≤ (j.factorial:ℝ))]
  refine mul_le_mul_of_nonneg_left ((pow_div_factorial_le_exp _ (abs_nonneg _) _).trans
    (exp_le_exp.mpr (le_mul_of_one_le_left (abs_nonneg _) ?_))) (abs_nonneg _)
  linarith only [h.1.large]

theorem mixed.numerator_mem (h : mixed P X Y L C) (ht : t ∈ Icc 0 L) :
    Integrable (fun w => Y w * exp (t*X w)) P := by
  refine h.2.2.1.mono' (h.2.1.mul (continuous_exp.comp_aestronglyMeasurable
    (h.1.measurable.const_mul t))) (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_exp]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (le_abs_self _) ht.1).trans
      (mul_le_mul_of_nonneg_right (by linarith only [ht.2,h.1.large]) (abs_nonneg _)))) (abs_nonneg _)

theorem mixed.approximate (h : mixed P X Y L C) (hr : r ≤ L) (ht : t ∈ Icc 0 r) :
    |numerator P X Y t - poly (coeff P X Y) t| ≤ error C r L := by
  let f := fun (j : ℕ) w => t^j * (Y w * (X w^j / j.factorial))
  have hf (j) : Integrable (f j) P := (h.monomial j).const_mul _
  have he : poly (coeff P X Y) t = ∫ w, ∑ j ∈ Finset.range 8, f j w ∂P := by
    rw [integral_finsetSum _ (fun j _ => hf j)]
    unfold poly coeff f
    exact Finset.sum_congr rfl fun _ _ => (integral_const_mul _ _).symm
  have hh (w) : (∑ j ∈ Finset.range 8, f j w) =
      Y w * ∑ j ∈ Finset.range 8, (t*X w)^j / j.factorial := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold f; rw [mul_pow]; ring
  have hp : 0 ≤ remainder 8 r L := by unfold remainder; positivity
  rw [numerator,he,← integral_sub (h.numerator_mem ⟨ht.1,ht.2.trans hr⟩)
    (integrable_finsetSum _ (fun j _ => hf j)),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.2.2.1.const_mul (remainder 8 r L))
    (.of_forall fun w => ?_)).trans ?_
  · rw [hh,← mul_sub,Real.norm_eq_abs,abs_mul,mul_left_comm (remainder 8 r L)]
    exact mul_le_mul_of_nonneg_left (taylor (zero_lt_one.trans_le h.1.large) hr ht _ _) (abs_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2.2.2 hp

theorem mixed.linear (h : mixed P X Y L C) (hC : 0 < C)
    (hr : 1 ≤ r) (hr' : r ≤ L) (hB : 0 ≤ B) (hy : (∫ w, Y w ∂P) = 0)
    (hb : ∀ t ∈ Icc 0 r, |numerator P X Y t| ≤ B) :
    |∫ w, Y w * X w ∂P| * r ≤ scale * (B + error C r L) ∧
    |numerator P X Y 1 - ∫ w, Y w * X w ∂P| ≤
      error C r L + 6 * (scale * (B + error C r L)) / r^2 := by
  have hp : 0 ≤ error C r L := by unfold error remainder; positivity
  have hh (t) (ht : t ∈ Icc 0 r) : |poly (coeff P X Y) t| ≤ B + error C r L := by
    have h' := h.approximate hr' ht
    rw [abs_le] at h' ⊢
    have h₀ := abs_le.mp (hb t ht)
    constructor <;> linarith only [h'.1,h'.2,h₀.1,h₀.2]
  have hc : coeff P X Y 0 = 0 := by simp [coeff,hy]
  have hc' : coeff P X Y 1 = ∫ w, Y w * X w ∂P := by simp [coeff]
  obtain ⟨ha,hd⟩ := interpolate hr (add_nonneg hB hp) hh
  rw [hc'] at ha
  rw [hc,sub_zero,hc'] at hd
  refine ⟨ha,(abs_sub_le _ (poly (coeff P X Y) 1) _).trans (add_le_add
    (h.approximate hr' ⟨zero_le_one,hr⟩) ?_)⟩
  exact (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hr))).mpr hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Interpolate

/-! Replace the two normalized responses by their linear terms.
After they are added, only the linear response to the much
smaller even part remains. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Interpolate

open MeasureTheory Real Set

variable {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X Z W Y : Ξ → ℝ} {C L t r B D : ℝ}

def response (P : Measure Ξ) (X Y : Ξ → ℝ) (t : ℝ) :=
  ∫ w, Y w ∂P.tilted (fun w => t * X w)

def penalty (B C r L : ℝ) :=
  B * (6/L) + (error C r L + 6 * (scale * (B*6 + error C r L)) / r^2)

omit [IsProbabilityMeasure P] in
theorem Moment.laplace (h : Moment P L X) (ht : t ∈ Icc 0 L) :
    Integrable (fun w => exp (t*X w)) P ∧ (∫ w, exp (t*X w) ∂P) ≤ 6 := by
  have ht' : t ≤ 4*L := by linarith only [ht.2,h.large]
  have hp (w) : exp (t*X w) ≤ exp (4*L*|X w|) :=
    exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self _) ht.1).trans
      (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)))
  have hi : Integrable (fun w => exp (t*X w)) P :=
    h.integrable.mono' (continuous_exp.comp_aestronglyMeasurable (h.measurable.const_mul t))
      (.of_forall fun w => (norm_of_nonneg (exp_pos _).le).trans_le (hp w))
  exact ⟨hi,(integral_mono hi h.integrable hp).trans h.bound⟩

theorem Moment.one (h : Moment P L X) :
    |(∫ w, exp (1*X w) ∂P)-1| ≤ 6/L := by
  have hL := zero_lt_one.trans_le h.large
  have hi := (h.laplace ⟨zero_le_one,h.large⟩).1
  calc _ = ‖∫ w, exp (1*X w)-1 ∂P‖ := by rw [integral_sub hi (integrable_const _)]; simp
    _ ≤ ∫ w, L⁻¹*exp (4*L*|X w|) ∂P := by
      refine norm_integral_le_of_norm_le (h.integrable.const_mul _) (.of_forall fun w => ?_)
      have ht := taylor hL h.large (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) (X w) 1
      simp only [remainder,Nat.factorial_one,Nat.cast_one,one_div,one_mul,pow_one,
        Finset.sum_range_one,pow_zero,Nat.factorial_zero,inv_one] at ht
      rw [Real.norm_eq_abs,one_mul]
      exact ht.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith only [hL] : 2*L ≤ 4*L) (abs_nonneg _))) (by positivity))
    _ ≤ _ := by
      rw [integral_const_mul,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h.bound (by positivity)

theorem Moment.formula (h : Moment P L X) (ht : t ∈ Icc 0 L) (Y : Ξ → ℝ) :
    numerator P X Y t = response P X Y t * (∫ w, exp (t*X w) ∂P) := by
  have hp := integral_exp_pos (h.laplace ht).1
  rw [← div_eq_iff hp.ne',numerator,← integral_div,response,integral_tilted]
  exact integral_congr_ae (.of_forall fun _ => by dsimp only; rw [smul_eq_mul]; ring)

theorem mixed.estimate (h : mixed P X Y L C) (hC : 0 < C)
    (hr : 1 ≤ r) (hr' : r ≤ L) (hB : 0 ≤ B) (hy : (∫ w, Y w ∂P) = 0)
    (hb : ∀ t ∈ Icc 0 r, |response P X Y t| ≤ B) :
    |∫ w, Y w * X w ∂P| ≤ scale * (B*6 + error C r L) / r ∧
    |response P X Y 1 - ∫ w, Y w * X w ∂P| ≤ penalty B C r L := by
  have hn (t) (ht : t ∈ Icc 0 r) : |numerator P X Y t| ≤ B*6 := by
    have ht' : t ∈ Icc 0 L := ⟨ht.1,ht.2.trans hr'⟩
    rw [h.1.formula ht',abs_mul]
    have hl := h.1.laplace ht'
    exact mul_le_mul (hb t ht) ((abs_of_pos (integral_exp_pos hl.1)).trans_le hl.2) (abs_nonneg _) hB
  obtain ⟨ha,hd⟩ := h.linear hC hr hr' (by positivity) hy hn
  refine ⟨(le_div_iff₀ (zero_lt_one.trans_le hr)).mpr ha,
    (abs_sub_le _ (numerator P X Y 1) _).trans (add_le_add ?_ hd)⟩
  rw [h.1.formula ⟨zero_le_one,h.1.large⟩,← mul_one_sub,abs_mul,abs_sub_comm]
  exact mul_le_mul (hb _ ⟨zero_le_one,hr⟩) h.1.one (abs_nonneg _) hB

theorem pair (hx : mixed P X Y L C) (hz : mixed P Z Y L C) (hw : mixed P W Y L C)
    (he : W =ᵐ[P] X+Z) (hC : 0 < C) (hr : 1 ≤ r) (hr' : r ≤ L)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hy : (∫ w, Y w ∂P) = 0)
    (hb : ∀ t ∈ Icc 0 r, |response P X Y t| ≤ B)
    (hb' : ∀ t ∈ Icc 0 r, |response P Z Y t| ≤ B)
    (hd : ∀ t ∈ Icc 0 r, |response P W Y t| ≤ D) :
    |response P X Y 1 + response P Z Y 1| ≤
      2 * penalty B C r L + scale * (D*6 + error C r L) / r := by
  have h₁ := abs_le.mp (hx.estimate hC hr hr' hB hy hb).2
  have h₂ := abs_le.mp (hz.estimate hC hr hr' hB hy hb').2
  have h₃ := abs_le.mp (hw.estimate hC hr hr' hD hy hd).1
  have hi : Integrable (fun w => Y w * X w) P := by simpa [Nat.factorial_one] using hx.monomial 1
  have hj : Integrable (fun w => Y w * Z w) P := by simpa [Nat.factorial_one] using hz.monomial 1
  have hh : (∫ w, Y w * W w ∂P) =
      (∫ w, Y w * X w ∂P) + ∫ w, Y w * Z w ∂P := by
    rw [← integral_add hi hj]
    refine integral_congr_ae ?_
    filter_upwards [he] with w hw' using by rw [hw',Pi.add_apply,mul_add]
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Interpolate
end
