module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Score
import Mathlib.Tactic

/-! Use a single entropy test for both time directions. Pairing the
exponential scores by convexity costs a factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Finset
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {b K R : ℝ} {n : ℕ} (w : Difference.Window b K R) (G : Graph N V E) (a : E → ℝ)

def potential (b c : ℝ) (rev : Bool) (ω : World N V E (2*n)) :=
  c * moderate G a b rev ω - 2 * c^2 * Ito.size b n * bill G a b rev ω

theorem joint (hb : 0 < b) (hn : 0 < n) (c : ℝ) :
    Moment (G.law (2*n) (Ito.size b n)) (fun ω =>
      ((∑ j ∈ Ito.later n, score G a b c false j ω) +
        ∑ j ∈ Ito.later n, score G a b c true j ω)/2) 0 :=
  Mesh.joint_moment G.pool (a := test G a b c false) (c := test G a b c true)
    (Ito.size_pos hb hn) (measurable_test G a hb hn c false)
      (measurable_test G a hb hn c true) (Ito.later n)

variable {ν : Measure (World N V E (2*n))} [IsProbabilityMeasure ν]
    (h : Support K R ν) (hn : 0 < n)
include w h hn

theorem integrable_potential (c : ℝ) (rev : Bool) : Integrable (potential G a b c rev) ν :=
  ((integrable_moderate w G a h hn rev).const_mul c).sub
    ((integrable_bill w G a h hn rev).const_mul _)

theorem integral_potential (c : ℝ) (rev : Bool) :
    (∫ ω, potential G a b c rev ω ∂ν) = c * (∫ ω, moderate G a b rev ω ∂ν) -
      2 * c^2 * Ito.size b n * (∫ ω, bill G a b rev ω ∂ν) := by
  unfold potential
  rw [integral_sub ((integrable_moderate w G a h hn rev).const_mul _)
    ((integrable_bill w G a h hn rev).const_mul _),integral_const_mul,integral_const_mul]

theorem integral_moderate (rev : Bool) :
    (∫ ω, moderate G a b rev ω ∂ν) = orientation rev *
      ((∫ ω, noise G a b rev ω ∂ν) - (∫ ω, tail G a b rev ω ∂ν)) := by
  unfold moderate
  rw [integral_const_mul,integral_sub (integrable_noise w G a h hn rev)
    (integrable_tail w G a h hn rev)]

theorem entropy_pair {H : ℝ} (he : Shift.Entropy ν (G.law (2*n) (Ito.size b n)) H) (c : ℝ) :
    c * ((∫ ω, moderate G a b false ω ∂ν)+(∫ ω, moderate G a b true ω ∂ν)) -
      2 * c^2 * Ito.size b n * ((∫ ω, bill G a b false ω ∂ν)+(∫ ω, bill G a b true ω ∂ν)) ≤
        2 * H := by
  have hi := integrable_potential w G a h hn c
  have hu : Integrable (fun ω =>
      (potential G a b c false ω + potential G a b c true ω)/2) ν :=
    ((hi false).fun_add (hi true)).div_const 2
  have hx := he (joint G a w.hb hn c) hu (h.ae.mono fun _ hw =>
    div_le_div_of_nonneg_right (add_le_add (score_sum w G a hn false hw c)
      (score_sum w G a hn true hw c)) two_pos.le)
  rw [integral_div,integral_add (hi false) (hi true),integral_potential w G a h hn,
    integral_potential w G a h hn] at hx
  linarith only [hx]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
