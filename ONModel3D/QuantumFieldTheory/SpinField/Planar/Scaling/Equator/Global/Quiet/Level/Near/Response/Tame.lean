module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential estimates with a linear and a quadratic cost
give one square-exponential scale. Integer tests suffice after
normalizing the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response

open Filter MeasureTheory Real Set
open scoped Topology

def reserve : ℝ := 4 * exp 3

def scaleFactor : ℝ := √(8 * reserve * rate)

theorem reserve_one : 1 ≤ reserve := by
  unfold reserve
  linarith only [one_le_exp (by norm_num : (0:ℝ) ≤ 3)]

theorem scale_pos : 0 < scaleFactor :=
  Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le reserve_one)) rate_pos)

private def coin (n : ℕ) (x : ℝ) := exp (2 - 2*(n:ℝ)^2) * exp (n*|x|)

private theorem finite_bound {x : ℝ} {N : ℕ} (hx : |x| < 4*N) :
    exp (rate * (x / scaleFactor)^2) ≤ 1 + reserve⁻¹ * ∑ n ∈ Finset.range N, coin n x := by
  have hR := zero_lt_one.trans_le reserve_one
  have h₁ := rate_pos
  have he : rate * (x / scaleFactor)^2 = reserve⁻¹ * (x^2/8) := by
    rw [div_pow,scaleFactor,sq_sqrt (by positivity)]
    field_simp
  have hh := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (x^2/8))
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ reserve_one)) (inv_nonneg.mpr hR.le)
    (sub_add_cancel 1 reserve⁻¹)
  rw [he]
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at hh
  refine hh.trans (add_le_add (sub_le_self _ (inv_nonneg.mpr hR.le))
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)))
  let m := ⌊|x|/4⌋₊
  have hm : m < N := (Nat.floor_lt (by positivity)).mpr (by linarith only [hx])
  have hv : (m:ℝ) ≤ |x|/4 := Nat.floor_le (by positivity)
  have hu : |x|/4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 0 ≤ (|x|/4-m)*(1-(|x|/4-m)) :=
    mul_nonneg (sub_nonneg.mpr hv) (by linarith only [hu])
  refine le_trans ?_ (Finset.single_le_sum (f := fun n => coin n x)
    (fun n _ => by unfold coin; positivity) (Finset.mem_range.mpr hm))
  rw [coin,← exp_add,exp_le_exp]
  nlinarith only [hp,hu,sq_abs x]

variable {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Ξ → ℝ}

omit [IsProbabilityMeasure P] in
private theorem coin_bound (n : ℕ) (h : (∫ w, exp (n*|X w|) ∂P) ≤
    2 * exp ((n:ℝ)+n^2)) :
    (∫ w, coin n (X w) ∂P) ≤ (2 * exp 3) * (1/2)^n := by
  unfold coin
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le two_pos exp_one_gt_two.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le he n)
    (by positivity : 0 ≤ 2*exp 3))
  rw [← exp_natCast_mul,mul_left_comm,← exp_add,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [sq_nonneg ((n:ℝ)-1)]))
    zero_le_two

theorem tame_of_coins (hm : Measurable X)
    (hi : ∀ n : ℕ, Integrable (fun w => exp (n*|X w|)) P)
    (hb : ∀ n : ℕ, (∫ w, exp (n*|X w|) ∂P) ≤ 2 * exp ((n:ℝ)+n^2)) :
    Tame P rate scaleFactor X := by
  let Z := fun n : ℕ => {w | |X w| < 4*n}.indicator X
  have ht (n : ℕ) : Tame P rate scaleFactor (Z n) := by
    have hz : Measurable (Z n) := hm.indicator (measurableSet_lt hm.abs measurable_const)
    have hh (i : ℕ) : Integrable (fun w => coin i (X w)) P := (hi i).const_mul _
    let U := fun w => 1 + reserve⁻¹ * ∑ i ∈ Finset.range n, coin i (X w)
    have hu : Integrable U P := (integrable_const _).add
      ((integrable_finsetSum _ fun i _ => hh i).const_mul _)
    have he (w) : exp (rate * (Z n w / scaleFactor)^2) ≤ U w := by
      by_cases hx : |X w| < 4*n
      · rw [show Z n w = X w from indicator_of_mem (s := {w | |X w| < 4*n}) hx _]
        exact finite_bound hx
      rw [show Z n w = 0 from indicator_of_notMem (s := {w | |X w| < 4*n}) hx _,zero_div,zero_pow (by decide),mul_zero,exp_zero]
      exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans reserve_one))
        (Finset.sum_nonneg fun i _ => by unfold coin; positivity))
    have hv : Integrable (fun w => exp (rate * (Z n w / scaleFactor)^2)) P :=
      hu.mono' (by fun_prop) (.of_forall fun w => (norm_of_nonneg (exp_pos _).le).trans_le (he w))
    refine ⟨hz.aestronglyMeasurable,hv,(integral_mono hv hu he).trans ?_⟩
    unfold U
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun i _ => hh i).const_mul _),
      integral_const_mul,integral_finsetSum _ fun i _ => hh i,integral_const,probReal_univ,one_smul]
    have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hl := hg.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] at hl
    have hc : (∑ i ∈ Finset.range n, ∫ w, coin i (X w) ∂P) ≤ reserve := by
      refine (Finset.sum_le_sum fun i _ => coin_bound i (hb i)).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*exp 3)).trans_eq
        (by unfold reserve; ring)
    have hr := zero_lt_one.trans_le reserve_one
    linarith only [(inv_mul_le_iff₀ hr).mpr (hc.trans_eq (mul_one reserve).symm)]
  refine Tame.limit ht hm.aestronglyMeasurable (.of_forall fun w => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |X w|] with n hn
  exact (indicator_of_mem (show w ∈ {w | |X w| < 4*n} by
    change |X w| < 4*(n:ℝ)
    linarith only [hn,abs_nonneg (X w)]) X).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response
end
