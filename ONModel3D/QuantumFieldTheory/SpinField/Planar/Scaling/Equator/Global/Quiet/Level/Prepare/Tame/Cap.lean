module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A one-sided cutoff suffices when exponentiating. The discarded
part is bounded by a shifted exponential, and the bounded factors
are Lipschitz functions of the readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tame

open Filter MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ σ l a : ℝ}
    {X : Ω → ℝ}

theorem exp_difference (x y : ℝ) : exp x - exp y ≤ (x-y) * exp x := by
  have h := add_one_le_exp (y-x)
  have he : exp y = exp x * exp (y-x) := by rw [← exp_add]; congr 1; ring
  rw [he]
  nlinarith only [h,exp_pos x]

theorem bounded_lipschitz (ha : 0 < a) (l y x : ℝ) :
    |exp (a * min y l) - exp (a * min x l)| ≤ (a * exp (a*l)) * |y - x| := by
  have hb (u v : ℝ) (h : v ≤ u) :
      |exp (a * min u l) - exp (a * min v l)| ≤ (a * exp (a*l)) * |u - v| := by
    have he := mul_le_mul_of_nonneg_left (min_le_min_right l h) ha.le
    rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr he))]
    refine (exp_difference _ _).trans ?_
    rw [← mul_sub,mul_right_comm a (exp (a*l))]
    have hh := (LipschitzWith.id.min_const l).dist_le_mul u v
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,id_eq] at hh
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) ha.le)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le))
      (exp_pos _).le (by positivity)
  rcases le_total x y with h|h
  · exact hb y x h
  rw [abs_sub_comm,abs_sub_comm y x]
  exact hb x y h

theorem capped (h : Tame P κ σ X) (hκ : 0 < κ) (hl : 0 ≤ l) :
    Tame P κ σ fun w => min (X w) l := by
  have hm : AEStronglyMeasurable (fun w => min (X w) l) P :=
    (continuous_id.min continuous_const).comp_aestronglyMeasurable h.measurable
  have he (w : Ω) : exp (κ * (min (X w) l / σ)^2) ≤ exp (κ * (X w / σ)^2) := by
    apply exp_le_exp.mpr
    rw [div_pow,div_pow]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg σ)) hκ.le
    rcases le_total (X w) l with hw|hw
    · rw [min_eq_left hw]
    rw [min_eq_right hw]
    exact pow_le_pow_left₀ hl hw 2
  have hi := h.integrable.mono'
    (continuous_exp.comp_aestronglyMeasurable (((hm.aemeasurable.div_const σ).pow_const 2).const_mul κ
      |>.aestronglyMeasurable))
    (.of_forall fun w => (norm_of_nonneg (exp_pos _).le).trans_le (he w))
  exact ⟨hm,hi,(integral_mono hi h.integrable he).trans h.bound⟩

theorem exp_mem (h : Tame P κ σ X) (hκ : 0 < κ) (hσ : 0 < σ) :
    MemLp (fun w => exp (X w)) 2 P := by
  have hm := continuous_exp.comp_aestronglyMeasurable h.measurable
  rw [memLp_two_iff_integrable_sq hm]
  refine (h.exp_abs hκ hσ 2).1.mono' (hm.pow 2) (.of_forall fun w => ?_)
  rw [norm_of_nonneg (sq_nonneg _),sq,← exp_add,two_mul]
  exact exp_le_exp.mpr (add_le_add (le_abs_self _) (le_abs_self _))

theorem cap_deviation (h : Tame P κ σ X) (hκ : 0 < κ) (hσ : 0 < σ) (l : ℝ) :
    Integrable (fun w => (X w - min (X w) l)^2) P ∧
    (∫ w, (X w - min (X w) l)^2 ∂P) ≤ (2 * exp (σ^2 / (2*κ) - l))^2 := by
  have hm : AEStronglyMeasurable (fun w => min (X w) l) P :=
    (continuous_id.min continuous_const).comp_aestronglyMeasurable h.measurable
  have hp (w : Ω) : (X w - min (X w) l)^2 ≤ exp (-2*l) * exp (2*|X w|) := by
    have hh : X w - min (X w) l ≤ exp (|X w| - l) := by
      rcases le_total (X w) l with hw|hw
      · rw [min_eq_left hw,sub_self]
        exact (exp_pos _).le
      rw [min_eq_right hw]
      linarith only [le_abs_self (X w),add_one_le_exp (|X w| - l)]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr (min_le_left _ _)) hh 2).trans_eq ?_
    rw [sq,← exp_add,← exp_add]
    congr 1
    ring
  obtain ⟨hi,hb⟩ := h.exp_abs hκ hσ 2
  have hj := hi.const_mul (exp (-2*l))
  have hk := hj.mono' ((h.measurable.sub hm).pow 2)
    (.of_forall fun w => (norm_of_nonneg (sq_nonneg _)).trans_le (hp w))
  refine ⟨hk,(integral_mono hk hj hp).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_
  rw [mul_left_comm,mul_pow,sq (exp _),← exp_add,← exp_add]
  have he : -2*l + 2^2 * σ^2 / (4*κ) = σ^2 / (2*κ) - l + (σ^2 / (2*κ) - l) := by
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tame
