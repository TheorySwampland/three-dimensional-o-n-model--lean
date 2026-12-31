module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the inner and outer radii reciprocally. After
division by the sampled amplitude, every error except that of
the fixed comparison hole decays exponentially. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real NonGaussian Stress.Fixed
open Selection.Observation.Estimate

variable {F : Frame} {T : Rate F.ν} {B C D K H a x y b d : ℝ}

private theorem short_exponential (hy : 0 ≤ y) (hx : 16*y ≤ x) (T : Rate F.ν) :
    exp (-(x/2)) ≤ exp (-(T.E.α*y)) ∧
    exp (-x)/(exp (-y))^2*(exp y)^4 ≤ exp (-(T.E.α*y)) := by
  have hh := mul_le_mul_of_nonneg_right T.E.test.small hy
  refine ⟨exp_le_exp.mpr (by linarith only [hy,hx,hh]),?_⟩
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_sub,← exp_add]
  push_cast
  exact exp_le_exp.mpr (by linarith only [hy,hx,hh])

private theorem short_gain (T : Rate F.ν)
    (hR : 128 ≤ exp (-y)*exp F.t) (hd : 0 < d)
    (hm : 64*(T.E.c:ℝ)*exp (-y) ≤ d) :
    Single.gain T.E.α (4096*Count.inner (exp F.t) (exp (-y))) ⌊d*exp F.t⌋₊ ≤
      128^T.E.α / d^T.E.α * exp (-(T.E.α*y)) := by
  have hu := (le_mul_of_one_le_left (exp_pos (-y)).le (show 1 ≤ 64*(T.E.c:ℝ) by
    have ht : (16:ℝ) ≤ T.E.c := by exact_mod_cast T.E.size
    linarith only [ht])).trans hm
  have h₁ : 1 ≤ d*exp F.t := (le_trans (by norm_num : (1:ℝ) ≤ 128) hR).trans
    (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
  refine (Count.outer_gain T.E (exp_pos _) hR hd h₁ hm).2.trans_eq ?_
  rw [div_rpow (exp_pos _).le hd.le,rpow_def_of_pos (exp_pos _),log_exp,
    show -y*T.E.α = -(T.E.α*y) by ring]
  ring

def traceConstant (F : Frame) (T : Rate F.ν) (B C D K H : ℝ) :=
  let d := traceRadius (-B)
  let J := traceBudget K B d
  let A := D^2*T.E.B*J
  let G := 128^T.E.α / d^T.E.α
  A*H*G + 12*(27*9^3)*D^3*T.E.B^2*traceBudget K B 1*64^2*C +
    A*(T.trace C*G + T.E.B*T.noise C)*dyadicCost (T.E.α/2)

theorem tracePrice_le (hC : 0 ≤ C) (hD : 0 < D) (hH : 0 ≤ H) (ha : 0 ≤ a)
    (hy : 0 ≤ y) (hx : 16*y ≤ x) (hb : 0 < b) (hb' : b ≤ 1)
    (hR : 128 ≤ exp (-y)*exp F.t)
    (hm : 64*(T.E.c:ℝ)*exp (-y) ≤ traceRadius (-B)) :
    F.tracePrice T B C D K H a x (exp (-y)) b (exp y) ≤
      F.traceConstant T B C D K H * (a*b^(T.E.α/2) + exp (-(T.E.α*y))) := by
  let d := traceRadius (-B)
  let J := traceBudget K B d
  let A := D^2*T.E.B*J
  let G := 128^T.E.α / d^T.E.α
  let E := exp (-(T.E.α*y))
  let W := dyadicCost (T.E.α/2)
  let R := 12*(27*9^3)*D^3*T.E.B^2*traceBudget K B 1*64^2*C
  have hd := traceRadius_pos (-B)
  have ht := T.E.test.gain
  have he := T.E.positive
  have hv := Count.volumeCost_pos
  have hJ := traceBudget_nonneg K B d
  have hA : 0 ≤ A := by unfold A; positivity
  have hE : 0 < E := exp_pos _
  have hG : 0 < G := by unfold G d; positivity
  have hW : 0 ≤ W := zero_le_one.trans (dyadicCost_ge (half_pos ht))
  have hY := traceBudget_nonneg K B 1
  have h₁ : 0 ≤ T.trace C := by unfold Rate.trace; positivity
  have h₂ : 0 ≤ T.noise C := by unfold Rate.noise; positivity
  have h₃ : 0 ≤ R := by unfold R; positivity
  have h₄ := rpow_nonneg hb.le (T.E.α/2)
  have hz : E ≤ a*b^(T.E.α/2)+E := le_add_of_nonneg_left (mul_nonneg ha h₄)
  have hg := (short_gain T hR hd hm).trans (mul_le_mul_of_nonneg_left hz hG.le)
  obtain ⟨hn,hr⟩ := short_exponential hy hx T
  have hp := (mul_le_of_le_one_right (exp_pos (-(x/2))).le
    (rpow_le_one hb.le hb' (half_pos ht).le)).trans (hn.trans hz)
  have ha' : a*b^(T.E.α/2) ≤ a*b^(T.E.α/2)+E := le_add_of_nonneg_right hE.le
  have h₅ := mul_le_mul_of_nonneg_left hg (show 0 ≤ A*H by positivity)
  have h₆ := mul_le_mul_of_nonneg_left (hr.trans hz) h₃
  have h₇ := mul_le_mul_of_nonneg_left ha'
    (show 0 ≤ A*T.trace C*G*W by positivity)
  have h₈ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ A*T.E.B*T.noise C*W by positivity)
  refine le_trans ?_ ((add_le_add (add_le_add h₅ h₆) (add_le_add h₇ h₈)).trans_eq ?_)
  · unfold tracePrice innerCost traceFee
    dsimp only [d,A,J,G,W,R]
    exact le_of_eq (by ring)
  unfold traceConstant
  dsimp only [d,A,J,G,W,R,E]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
