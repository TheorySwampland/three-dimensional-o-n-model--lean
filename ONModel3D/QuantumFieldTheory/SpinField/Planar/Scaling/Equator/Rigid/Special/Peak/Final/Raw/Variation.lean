module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Fraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! A smooth model on a fixed parameter box for the logarithmic
length increment. The same normalization as for the chord gate
cancels both large spatial denominators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Source.Motion
open Source.Gate (Data mark parameters ratio coeff polynomial denom depth depth_pos
  safe safe_eq safe_pos fixed factor factor_pos)
open scoped ContDiff Topology

variable {t s u A B : ℝ} {x y z v p : Point 2}

def parameter (t s u A : ℝ) (x y : Point 2) : Data :=
  (Source.Gate.fixed s u x A,parameters (mark s u x) (ratio t s u x • y) 0)

def delta (d : Data) (v : Point 2) :=
  log (safe (denom d v)) - log (safe (denom d 0)) -
    Angular.logarithm d.1.1 v - Angular.logarithm d.1.2.1 v

set_option maxHeartbeats 800000 in
theorem delta_regular : ContDiff ℝ ∞ (Function.uncurry delta) := by
  let F := fun v : Data × Point 2 => log (safe (denom v.1 v.2))
  have h : ContDiff ℝ ∞ F :=
    (Angular.safe_regular.comp Source.Gate.smooth_denom).log fun _ => (safe_pos _).ne'
  have h₁ : ContDiff ℝ ∞ (F ∘ (fun p : Data × Point 2 => (p.1,0))) :=
    h.comp (contDiff_fst.prodMk contDiff_const)
  have h₂ : ContDiff ℝ ∞ (Function.uncurry Angular.logarithm ∘
      (fun p : Data × Point 2 => (p.1.1.1,p.2))) :=
    Angular.logarithm_regular.comp (by fun_prop)
  have h₃ : ContDiff ℝ ∞ (Function.uncurry Angular.logarithm ∘
      (fun p : Data × Point 2 => (p.1.1.2.1,p.2))) :=
    Angular.logarithm_regular.comp (by fun_prop)
  have hh := ((h.sub h₁).sub h₂).sub h₃
  exact hh

theorem denominator (t : ℝ) (hs : 0 < s) (u A : ℝ) (x y v : Point 2) :
    denom (parameter t s u A x y) v =
      (polynomial (coeff s x A) v * (depth (mark s u x + ratio t s u x • y))⁻¹)^2 *
        (1 + Source.quadratic (mark s u (x+A • v)+ratio t s u (x+A • v) • y)) := by
  have he := Source.Gate.denom_eq hs 1 t u A x y v
  exact he

theorem exp_delta (t : ℝ) (hs : 0 < s) (u A : ℝ) (x y v : Point 2) :
    exp (lengthLog t s (x+A • v) u y - lengthLog t s x u y) =
      denom (parameter t s u A x y) v / denom (parameter t s u A x y) 0 /
      polynomial (coeff s x A) v / polynomial (coeff (u^2*s) x A) v := by
  have hu := mul_nonneg (sq_nonneg u) hs.le
  have ha := D_pos hs.le x
  have hb := D_pos hu x
  have h₁ := factor_pos hs.le x A v
  have h₂ := factor_pos hu x A v
  have h₃ := depth_pos (mark s u x + ratio t s u x • y)
  have h₄ : 0 < 1 + Source.quadratic (mark s u x + ratio t s u x • y) :=
    add_pos_of_pos_of_nonneg one_pos (Source.quadratic_nonneg _)
  rw [exp_sub,Source.Gate.length _ hs,Source.Gate.length _ hs,
    Source.Gate.U_eq,Source.Gate.U_eq,Source.Gate.factor hs.le,Source.Gate.factor hu,
    denominator t hs,denominator t hs,Source.Gate.polynomial_zero,smul_zero,add_zero]
  field_simp

set_option maxHeartbeats 600000 in
theorem delta_germ (t : ℝ) (hs : 0 < s) (u A : ℝ) (x y : Point 2) :
    delta (parameter t s u A x y) =ᶠ[𝓝 0] fun v =>
      lengthLog t s (x+A • v) u y - lengthLog t s x u y := by
  let d := parameter t s u A x y
  have hc : Continuous (denom d) := Source.Gate.smooth_denom.continuous.uncurry_left _
  have hh : 1/16 < denom d 0 := (Source.Gate.denom_bounds _ _ _ _).1
  filter_upwards [Angular.safe_local d.1.1,Angular.safe_local d.1.2.1,
    hc.continuousAt.eventually (lt_mem_nhds hh)] with v hv hw he
  apply exp_injective
  change exp (delta d v) = _
  rw [delta,Angular.logarithm,Angular.logarithm,exp_sub,exp_sub,exp_sub,
    exp_log (safe_pos _),exp_log (safe_pos _),exp_log (safe_pos _),exp_log (safe_pos _),
    safe_eq he.le,safe_eq hh.le,hv.1,hw.1]
  exact (exp_delta t hs u A x y v).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile
end
