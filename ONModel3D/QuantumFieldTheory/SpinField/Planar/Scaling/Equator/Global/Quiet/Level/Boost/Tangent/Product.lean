module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Relative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Clip
public import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An angular exponential times a boundary reading is continuous in square mean under a common Gaussian bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Tangent


open Critical Filter MeasureTheory Real Polar
open scoped Topology

variable {Q : FieldLaw 2} {σ τ : ℝ} {x y : Lp ℝ 2 Q.toMeasure}
    {X Y : ℕ → Lp ℝ 2 Q.toMeasure}

theorem tame_add (hx : Tame Q.toMeasure rate σ x) (hy : Tame Q.toMeasure rate τ y)
    (hs : 0 < σ) (ht : 0 < τ) : Tame Q.toMeasure rate (2*max σ τ) (x+y : Lp ℝ 2 Q.toMeasure) :=
  (Tame.add rate_pos (hx.mono rate_pos hs (le_max_left _ _))
    (hy.mono rate_pos ht (le_max_right _ _))).congr (Lp.coeFn_add _ _).symm

theorem tame_absLp (hx : Tame Q.toMeasure rate σ x) :
    Tame Q.toMeasure rate σ (|x| : Lp ℝ 2 Q.toMeasure) := by
  refine Polar.tame_abs hx ?_
  filter_upwards [Lp.coeFn_abs x] with w hw
  rw [hw,abs_abs]

theorem product_mem (hx : Tame Q.toMeasure rate σ x) (hy : Tame Q.toMeasure rate τ y)
    (hs : 0 < σ) (ht : 0 < τ) : MemLp (fun w => x w * exp (y w)) 2 Q.toMeasure := by
  have hh := tame_add (tame_absLp hx) hy hs ht
  refine (hh.exp_mem rate_pos (mul_pos two_pos (hs.trans_le (le_max_left σ τ)))).of_le
    (hx.measurable.mul (continuous_exp.comp_aestronglyMeasurable hy.measurable)) ?_
  filter_upwards [Lp.coeFn_abs x,Lp.coeFn_add |x| y] with w hw ha
  rw [norm_mul,Real.norm_eq_abs,norm_of_nonneg (exp_pos _).le,norm_of_nonneg (exp_pos _).le,
    ha,Pi.add_apply,hw,exp_add]
  exact mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
    (add_one_le_exp _)) (exp_pos _).le

private theorem support (a b u v : ℝ) :
    |a*exp u-b*exp v| ≤ |exp (|a-b|+u)-exp u| + |exp (|b|+u)-exp (|b|+v)| := by
  have he : a*exp u-b*exp v = (a-b)*exp u+b*(exp u-exp v) := by ring
  rw [he,exp_add,exp_add,exp_add,← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    refine le_trans ?_ (le_abs_self _)
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp |a-b|) (exp_pos u).le
    linarith only [hh]
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
    (add_one_le_exp _)) (abs_nonneg _)

private theorem abs_lim (p : Tendsto X atTop (𝓝 0)) :
    Tendsto (fun n => |X n|) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at p ⊢
  refine p.congr fun n => Lp.norm_eq_norm_of_ae_eq ?_
  filter_upwards [Lp.coeFn_abs (X n)] with w hw
  rw [hw,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]

theorem weighted_tendsto (hX : ∀ n, Tame Q.toMeasure rate σ (X n))
    (hY : ∀ n, Tame Q.toMeasure rate τ (Y n)) (hs : 0 < σ) (ht : 0 < τ)
    (p : Tendsto X atTop (𝓝 x)) (q : Tendsto Y atTop (𝓝 y)) :
    let hx : Tame Q.toMeasure rate σ x := (tame_closed Q _).mem_of_tendsto p (.of_forall hX)
    let hy : Tame Q.toMeasure rate τ y := (tame_closed Q _).mem_of_tendsto q (.of_forall hY)
    Tendsto (fun n => (product_mem (hX n) (hY n) hs ht).toLp _) atTop
      (𝓝 ((product_mem hx hy hs ht).toLp _)) := by
  intro hx hy
  let D (n : ℕ) := X n - x
  have hd (n) : Tame Q.toMeasure rate (2*max σ σ) (D n) :=
    by simpa only [D,sub_eq_add_neg] using tame_add (hX n) (tame_neg hx) hs hs
  have hr := mul_pos two_pos (hs.trans_le (le_max_left σ σ))
  have ha (n) := tame_add (tame_absLp (hd n)) (hY n) hr ht
  have hb (n) := tame_add (tame_absLp hx) (hY n) hs ht
  have hc := tame_add (tame_absLp hx) hy hs ht
  have he : Tendsto (fun n => |D n|+Y n) atTop (𝓝 y) := by
    have hl : Tendsto D atTop (𝓝 0) := by simpa only [sub_self] using p.sub_const x
    simpa only [zero_add] using (abs_lim hl).add q
  have hh : 0 < 2*max (2*max σ σ) τ := by positivity
  have hh' : 0 < 2*max σ τ := by positivity
  have hi := (tame_closed Q _).mem_of_tendsto he (.of_forall ha)
  have ha' := (exponential_tendsto hh ha hi he).sub (exponential_tendsto ht hY hy q)
  have hb' := exponential_tendsto hh' hb hc ((tendsto_const_nhds (x := |x|)).add q)
  have hz : exponential hh hi = exponential ht hy :=
    Lp.ext ((exponential_ae hh hi).trans (exponential_ae ht hy).symm)
  rw [hz,sub_self] at ha'
  have hz' := hb'.sub_const (exponential hh' hc)
  rw [sub_self] at hz'
  have hd' := (abs_lim ha').add (abs_lim hz')
  rw [add_zero] at hd'
  have hu := hd'.norm
  rw [norm_zero] at hu
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => Lp.norm_le_norm_of_ae_le ?_) hu)
  let P := (product_mem (hX n) (hY n) hs ht).toLp _
  let Q₀ := (product_mem hx hy hs ht).toLp _
  let A := exponential hh (ha n) - exponential ht (hY n)
  let B := exponential hh' (hb n) - exponential hh' hc
  filter_upwards [Lp.coeFn_sub P Q₀,Lp.coeFn_add |A| |B|,Lp.coeFn_abs A,Lp.coeFn_abs B,
    (product_mem (hX n) (hY n) hs ht).coeFn_toLp,(product_mem hx hy hs ht).coeFn_toLp,
    Lp.coeFn_sub (exponential hh (ha n)) (exponential ht (hY n)),
    Lp.coeFn_sub (exponential hh' (hb n)) (exponential hh' hc),
    exponential_ae hh (ha n),exponential_ae ht (hY n),exponential_ae hh' (hb n),exponential_ae hh' hc,
    Lp.coeFn_add |D n| (Y n),Lp.coeFn_add |x| (Y n),Lp.coeFn_add |x| y,
    Lp.coeFn_abs (D n),Lp.coeFn_abs x,Lp.coeFn_sub (X n) x] with w h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈
  change ‖(P-Q₀) w‖ ≤ ‖(|A|+|B| : Lp ℝ 2 Q.toMeasure) w‖
  rw [h₁,h₂,Pi.sub_apply,Pi.add_apply,h₃,h₄]
  dsimp only [P,Q₀,A,B]
  rw [h₅,h₆,h₇,h₈,Pi.sub_apply,Pi.sub_apply,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,
    Pi.add_apply,Pi.add_apply,Pi.add_apply,h₁₆,h₁₇]
  unfold D
  rw [h₁₈,Pi.sub_apply,Real.norm_eq_abs,norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact support _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Tangent
end
