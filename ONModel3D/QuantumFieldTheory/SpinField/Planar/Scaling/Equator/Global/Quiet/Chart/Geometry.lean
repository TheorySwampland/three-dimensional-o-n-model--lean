module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Chart.Radius
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both signed charts are decreasing. For the interior tangency the
other radius is negative. For the exterior tangency its variation is
smaller than the change from dividing by the active radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chart

open Set Real
open Loop.Probe.Tip.Chart

variable {p t : ℝ} {j : End}

def rate (p t : ℝ) := (1+p^2) * ((1/10000)/(pole p-t)^2)

def speed (p : ℝ) : End → ℝ → ℝ
  | .inner, t => -((rate p t*t-other p t)/t^2)
  | .outer, t => (rate p t*t-other p t)/t^2

theorem derivative (hp : Small p) (ht : t ∈ range p j) :
    HasDerivAt (ratio p j) (speed p j t) t := by
  have ha : HasDerivAt (other p) (rate p t) t := by
    have hb := (hasDerivAt_const t (1/10000 : ℝ)).div
      ((hasDerivAt_id t).const_sub (pole p)) (hp.away ht)
    simpa only [other, rate, Pi.div_apply, id_eq,zero_mul,mul_neg,mul_one,sub_neg_eq_add,zero_add]
      using! (hb.const_add (101/100)).const_mul (1+p^2)
  have hh := ha.div (hasDerivAt_id t) (hp.positive ht).ne'
  cases j with
  | inner => simpa only [ratio,speed,id_eq,mul_one] using! hh.neg
  | outer => simpa only [ratio,speed,id_eq,mul_one] using! hh.sub_const 2

theorem continuous_ratio (hp : Small p) (j : End) :
    ContinuousOn (ratio p j) (range p j) :=
  fun _ ht => (derivative hp ht).continuousAt.continuousWithinAt

theorem bounded (hp : Small p) (j : End) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ range p j, |speed p j t| ≤ C := by
  have ha : ContinuousOn (fun t => pole p - t) (range p j) :=
    continuousOn_const.sub continuousOn_id
  have hb : ContinuousOn (other p) (range p j) :=
    continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.div ha (fun _ ht => hp.away ht)))
  have hc : ContinuousOn (rate p) (range p j) :=
    continuousOn_const.mul (continuousOn_const.div (ha.pow 2)
      fun _ ht => pow_ne_zero _ (hp.away ht))
  have hd := ((hc.mul continuousOn_id).sub hb).div (continuousOn_id.pow 2)
    (fun _ ht => pow_ne_zero _ (hp.positive ht).ne')
  have he : ContinuousOn (speed p j) (range p j) := by
    cases j
    · exact hd.neg
    · exact hd
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  exact ⟨max C 0,le_max_right _ _,fun t ht => (hC t ht).trans (le_max_left _ _)⟩

private theorem inner_sign (_hp : Small p) (ht : t ∈ range p .inner) :
    other p t < 0 := by
  apply mul_neg_of_pos_of_neg (by positivity)
  have hz : pole p - t < 0 := by linarith only [(inner_mem ht).1]
  have hh : 1/10000 / (pole p - t) < -(101/100) :=
    (div_lt_iff_of_neg hz).mpr (by linarith only [(inner_mem ht).2])
  linarith only [hh]

private theorem outer_sign (hp : Small p) (ht : t ∈ range p .outer) :
    rate p t * t < other p t := by
  have hd : 1/2 < pole p-t := by linarith only [hp.pole_mem.1,(outer_mem ht).2]
  have hu : 0 < pole p-t := lt_trans (by norm_num) hd
  unfold rate other
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  refine lt_add_of_lt_of_nonneg ?_ (by positivity)
  rw [← mul_div_right_comm,div_lt_iff₀ (sq_pos_of_pos hu)]
  linarith only [(outer_mem ht).2,pow_le_pow_left₀ (by norm_num) hd.le 2]

theorem anti (hp : Small p) (j : End) : StrictAntiOn (ratio p j) (range p j) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) (continuous_ratio hp j) ?_
  intro t ht
  have ht' : t ∈ range p j := interior_subset ht
  rw [(derivative hp ht').deriv]
  have ht₀ := hp.positive ht'
  cases j with
  | inner =>
    apply neg_neg_of_pos
    have hr : 0 < rate p t := mul_pos (by positivity)
      (div_pos (by norm_num) (sq_pos_of_ne_zero (hp.away ht')))
    exact div_pos (sub_pos.mpr ((inner_sign hp ht').trans (mul_pos hr ht₀))) (sq_pos_of_pos ht₀)
  | outer => exact div_neg_of_neg_of_pos (sub_neg.mpr (outer_sign hp ht')) (sq_pos_of_pos ht₀)

private theorem ends (hp : Small p) (j : End) :
    ratio p j (right p j) ≤ 1 ∧ 2 ≤ ratio p j (left p j) := by
  have hr := hp.positive (show right p j ∈ range p j from ⟨(ordered p j).le,le_rfl⟩)
  have hl := hp.positive (show left p j ∈ range p j from ⟨le_rfl,(ordered p j).le⟩)
  cases j with
  | inner =>
    rw [ratio,ratio,neg_le,le_neg,le_div_iff₀ hr,div_le_iff₀ hl]
    norm_num [other,left,right,pole]
    constructor <;> linarith only [hp.square,sq_nonneg p]
  | outer =>
    rw [ratio,ratio,sub_le_iff_le_add,le_sub_iff_add_le,div_le_iff₀ hr,le_div_iff₀ hl]
    have hd : 1/2 < pole p - 3/8 := by linarith only [hp.pole_mem.1]
    have he : 0 < pole p - 1/5 := by linarith only [hp.pole_mem.1]
    simp only [other,right,left]
    constructor
    · have hb : 1/10000 / (pole p-3/8) ≤ 1/1000 :=
        (div_le_iff₀ (by linarith only [hd])).mpr (by linarith only [hd])
      linarith only [hp.square,hb,mul_le_mul hp.square hb (by positivity) (by norm_num)]
    · linarith only [sq_nonneg p,show 0 ≤ 1/10000 / (pole p-1/5) by positivity,
        mul_nonneg (sq_nonneg p) (show 0 ≤ 1/10000 / (pole p-1/5) by positivity)]

theorem cover (hp : Small p) (j : End) : Icc (1:ℝ) 2 ⊆ ratio p j '' range p j :=
  (Icc_subset_Icc (ends hp j).1 (ends hp j).2).trans
    (intermediate_value_Icc' (ordered p j).le (continuous_ratio hp j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chart
end
