module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Score
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The motion is monotone inside the fixed chord ball. Its normal
speed is bounded below by a constant times the squared distance to
the nearer endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame

open Real Set
open scoped RealInnerProductSpace

variable (f : Frame) {y : Space} {p : ℝ × ℝ} {w t u d : ℝ}

def heading (p : ℝ × ℝ) (w t : ℝ) := f.hand • skew (f.upright p w t) (f.contact p w t)

def gain (a w s t : ℝ) (y : Space) := (a+t) - ⟪f.rail a w s t,y⟫

def travel (p : ℝ × ℝ) (w t : ℝ) (y : Space) :=
  if ⟪f.heading p w t,y⟫ ≤ 0 then f.gain p.1 w (-1) t y
  else f.gain p.2 w 1 (clock p w t) y

theorem gain_eq {a s : ℝ} (ha : |a| ≤ 10) (hw : w ∈ small)
    (hs : s^2 = 1) (hy : ‖y‖ = 1) (t : ℝ) :
    f.gain a w s t y = f.score a y + t * (‖y-f.anchor a w s‖^2/2) := by
  have h : ‖f.anchor a w s‖ = 1 := by
    rw [norm_eq_sqrt_real_inner,f.anchor_unit ha hw hs,sqrt_one]
  rw [gain,rail,inner_add_left,real_inner_smul_left,score,← chord h hy]
  ring

theorem travel_eq (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) (y : Space) :
    f.travel p w t y = (f.moved hp hw ht).depth (pair w t p) y := by
  rw [depth,score,score,f.moved_left hp hw ht,f.moved_right hp hw ht]
  rfl

theorem heading_continuous (hp : p ∈ launch) (hw : w ∈ small) :
    ContinuousOn (f.heading p w) small := by
  have hc : ContinuousOn (clock p w) small := by
    refine continuousOn_id.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      (fun t ht => ?_)
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (denominator hp hw ht).1).ne'
  have h₁ : ContinuousOn (f.rail p.1 w (-1)) small :=
    continuousOn_const.add (continuousOn_id.smul continuousOn_const)
  have h₂ : ContinuousOn (fun t => f.rail p.2 w 1 (clock p w t)) small :=
    continuousOn_const.add (hc.smul continuousOn_const)
  have h₃ : ContinuousOn (fun t => ((pair w t p).1 - (pair w t p).2)⁻¹) small :=
    ((continuousOn_const.add continuousOn_id).sub (continuousOn_const.add hc)).inv₀
      fun _ ht => pair_ne hp hw ht
  have h₄ : ContinuousOn (f.contact p w) small := h₃.smul (h₁.sub h₂)
  have h₅ : ContinuousOn (f.upright p w) small :=
    h₁.sub ((continuousOn_const.add continuousOn_id).smul h₄)
  exact (show ContinuousOn (fun _ : ℝ => f.hand) small from continuousOn_const).smul (continuous_skew.comp_continuousOn (h₅.prodMk h₄))

theorem in_frame (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small)
    (hy : ‖y-f.base‖ ≤ w) : ‖y-(f.moved hp hw ht).base‖ ≤ 1/100 := by
  have h := f.contact_bound hp hw ht
  rw [norm_sub_rev] at h
  refine (norm_sub_le_norm_sub_add_norm_sub y f.base _).trans ?_
  exact (add_le_add hy h).trans (by
    linarith only [hw.2,mul_le_mul ht.2 hw.2 hw.1 (by norm_num)])

theorem progress (hp : p ∈ launch) (hw : w ∈ small)
    (ht : t ∈ small) (hu : u ∈ small) (htu : t ≤ u)
    (hy : ‖y‖ = 1) (hr : ‖y-f.base‖ ≤ w)
    (hd : 0 ≤ d) (h₁ : d ≤ ‖y-f.anchor p.1 w (-1)‖) (h₂ : d ≤ ‖y-f.anchor p.2 w 1‖) :
    min (2*f.travel p w t y) (f.travel p w t y/2) + (u-t)*(d^2/8)/2 ≤ f.travel p w u y := by
  have hi : Icc t u ⊆ small := Icc_subset_Icc ht.1 hu.2
  refine rise (a := fun s => f.gain p.1 w (-1) s y)
    (b := fun s => f.gain p.2 w 1 (clock p w s) y) (s := fun s => ⟪f.heading p w s,y⟫)
    (by positivity) htu (((f.heading_continuous hp hw).inner continuousOn_const).mono hi) ?_ ?_ ?_
  · intro i _ j _ hij
    rw [gain_eq f hp.1 hw (by norm_num) hy,gain_eq f hp.1 hw (by norm_num) hy]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h₁ 2) (sub_nonneg.mpr hij),
      mul_nonneg (sub_nonneg.mpr hij) (sq_nonneg d)]
  · intro i hii j hjj hij
    rw [gain_eq f hp.2.1 hw (by norm_num) hy,gain_eq f hp.2.1 hw (by norm_num) hy]
    linarith only [mul_le_mul (clock_increase hp hw (hi hii) (hi hjj) hij).1
      (pow_le_pow_left₀ hd h₂ 2) (sq_nonneg d)
      (sub_nonneg.mpr (show clock p w i ≤ clock p w j from sub_nonneg.mp
        ((div_nonneg (sub_nonneg.mpr hij) (by norm_num)).trans
          (clock_increase hp hw (hi hii) (hi hjj) hij).1)))]
  intro k hk he
  have hg := f.in_frame hp hw (hi hk) hr
  obtain ⟨ha,hb⟩ := pair_bounds hp hw (hi hk)
  let g := f.moved hp hw (hi hk)
  have hx : ⟪g.tangent,y⟫ = 0 := he
  have hz := And.intro (g.switch ha hb hy hg hx) (g.switch hb ha hy hg hx)
  unfold score at hz
  rw [show g = f.moved hp hw (hi hk) from rfl,f.moved_left hp hw (hi hk),
    f.moved_right hp hw (hi hk)] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame
end
