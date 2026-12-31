module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Envelope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A critical disk in the interior of an interval touches
one of the two concentric supporting circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric Real Filter
open scoped Topology

def along (x : ℂ) (u : ℝ) := x.re*cos u + x.im*sin u
def across (x : ℂ) (u : ℝ) := x.re*(-sin u) + x.im*cos u

def score (θ d r : ℝ) (x : ℂ) (u : ℝ) :=
  power (post θ d u r) (size θ d r) x

theorem score_eq (θ d r : ℝ) (x : ℂ) (u : ℝ) :
    score θ d r x u = size θ d r^2 - ‖x‖^2 - offset θ d r^2 +
      2*offset θ d r*along x u := by
  rw [score,power,post,Complex.dist_eq,Complex.sq_norm,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_smul,unit_norm,mul_one,
    Real.norm_eq_abs,sq_abs]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,unit,along]
  ring

theorem continuous_score (θ d r : ℝ) :
    Continuous (fun p : ℂ × ℝ => score θ d r p.1 p.2) := by
  simp only [score_eq,along]
  fun_prop

theorem derivative (θ d r : ℝ) (x : ℂ) (u : ℝ) :
    HasDerivAt (score θ d r x) (2*offset θ d r * across x u) u := by
  have he : score θ d r x = fun v => size θ d r^2 - ‖x‖^2 - offset θ d r^2 +
      2*offset θ d r*along x v := funext (score_eq θ d r x)
  rw [he]
  exact ((((hasDerivAt_cos u).const_mul x.re).add
    ((hasDerivAt_sin u).const_mul x.im)).const_mul (2*offset θ d r)).const_add _

theorem across_sq (x : ℂ) (u : ℝ) : along x u ^ 2 + across x u ^ 2 = ‖x‖^2 := by
  rw [along,across,Complex.sq_norm,Complex.normSq_apply]
  linarith only [congrArg (fun t => (x.re^2+x.im^2)*t) (sin_sq_add_cos_sq u)]

def ringSet (θ d r : ℝ) :=
  sphere (0:ℂ) (size θ d r + offset θ d r) ∪ sphere 0 (size θ d r - offset θ d r)

variable {θ d r s t u : ℝ} {x : ℂ}

theorem circular (h : Data θ d r) (hz : score θ d r x u = 0) (hc : across x u = 0) :
    x ∈ ringSet θ d r := by
  have he := across_sq x u
  rw [hc,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  rw [score_eq] at hz
  rw [ringSet,mem_union,mem_sphere,mem_sphere,dist_zero_right]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh|hh
  · rw [hh] at hz
    have ht : (‖x‖-offset θ d r)^2 = size θ d r^2 := by linarith only [hz]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hh|hh
    · exact .inl (by linarith only [hh])
    linarith only [hh,h.range.1,h.offset_bounds.2,norm_nonneg x]
  rw [hh] at hz
  have ht : (‖x‖+offset θ d r)^2 = size θ d r^2 := by linarith only [hz]
  have hv := (sq_eq_sq₀ (add_nonneg (norm_nonneg _) h.offset_bounds.1.le)
    (show 0 ≤ size θ d r by linarith only [h.range.1])).mp ht
  exact .inr (by linarith only [hv])

def support (θ d r s t : ℝ) :=
  (sphere (post θ d s r) (size θ d r) ∪ sphere (post θ d t r) (size θ d r)) ∪ ringSet θ d r

theorem touching (h : Data θ d r) (hu : u ∈ Icc s t) (hz : score θ d r x u = 0)
    (hm : (∀ v ∈ Icc s t, score θ d r x v ≤ score θ d r x u) ∨
      (∀ v ∈ Icc s t, score θ d r x u ≤ score θ d r x v)) :
    x ∈ support θ d r s t := by
  have he : dist x (post θ d u r) = size θ d r :=
    (sq_eq_sq₀ dist_nonneg (show 0 ≤ size θ d r by linarith only [h.range.1])).mp
      (sub_eq_zero.mp hz).symm
  rcases hu.1.eq_or_lt with heq|ha
  · subst s
    exact .inl (.inl (mem_sphere.mpr he))
  rcases hu.2.eq_or_lt with heq|hb
  · subst t
    exact .inl (.inr (mem_sphere.mpr he))
  refine Or.inr (circular h hz ?_)
  have hi : 2*offset θ d r*across x u = 0 := by
    rcases hm with hm|hm
    · have hl : IsLocalMax (score θ d r x) u := by
        filter_upwards [Icc_mem_nhds ha hb] with v hv
        exact hm v hv
      exact hl.hasDerivAt_eq_zero (derivative ..)
    have hl : IsLocalMin (score θ d r x) u := by
      filter_upwards [Icc_mem_nhds ha hb] with v hv
      exact hm v hv
    exact hl.hasDerivAt_eq_zero (derivative ..)
  exact (mul_eq_zero.mp hi).resolve_left (mul_pos two_pos h.offset_bounds.1).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
