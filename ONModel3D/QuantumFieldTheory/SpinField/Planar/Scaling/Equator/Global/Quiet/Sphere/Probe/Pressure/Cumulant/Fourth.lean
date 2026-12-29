module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Cumulant
import Mathlib.Tactic.Ring

/-! Differentiating the third cumulant under the same affine tilt
produces the fourth cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical

variable {Q : FieldLaw 2} {q u f g k : RealTest}

def fourthCumulant (Q : FieldLaw 2) (q u f g k : RealTest) : ℝ :=
  rawMoment Q q [u,f,g,k] -
    (mean Q q u * rawMoment Q q [f,g,k] + mean Q q f * rawMoment Q q [u,g,k] +
      mean Q q g * rawMoment Q q [u,f,k] + mean Q q k * rawMoment Q q [u,f,g]) -
    (rawMoment Q q [u,f] * rawMoment Q q [g,k] + rawMoment Q q [u,g] * rawMoment Q q [f,k] +
      rawMoment Q q [u,k] * rawMoment Q q [f,g]) +
    2 * (rawMoment Q q [u,f] * mean Q q g * mean Q q k +
      rawMoment Q q [u,g] * mean Q q f * mean Q q k +
      rawMoment Q q [u,k] * mean Q q f * mean Q q g +
      rawMoment Q q [f,g] * mean Q q u * mean Q q k +
      rawMoment Q q [f,k] * mean Q q u * mean Q q g +
      rawMoment Q q [g,k] * mean Q q u * mean Q q f) -
    6 * mean Q q u * mean Q q f * mean Q q g * mean Q q k

private theorem rawMoment_deriv_cons (hr : FirstZero.RegularLaw Q)
    (hq : HasCompactSupport ⇑q) (hu : HasCompactSupport ⇑u) (l : List RealTest) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rawMoment Q (q+s • u) l)
      (rawMoment Q (q+t • u) (u::l) - rawMoment Q (q+t • u) l * mean Q (q+t • u) u) t := by
  have h : rawMoment Q (q+t • u) (l++[u]) = rawMoment Q (q+t • u) (u::l) :=
    rawMoment_perm _ _ (List.perm_append_comm (l₁ := l) (l₂ := [u]))
  simpa only [h] using rawMoment_deriv_compact hr hq hu l t

theorem cumulant_deriv_compact (hr : FirstZero.RegularLaw Q)
    (hq : HasCompactSupport ⇑q) (hu : HasCompactSupport ⇑u) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cumulant Q (q+s • u) f g k)
      (fourthCumulant Q (q+t • u) u f g k) t := by
  have hm (v : RealTest) := mean_deriv_compact (g := v) hr hq hu t
  have hp (l : List RealTest) := rawMoment_deriv_cons hr hq hu l t
  have h := ((((hp [f,g,k]).sub ((hm f).mul (hp [g,k]))).sub
    ((hm g).mul (hp [f,k]))).sub ((hm k).mul (hp [f,g]))).add
      ((((hm f).const_mul 2).mul (hm g)).mul (hm k))
  unfold cumulant
  refine h.congr_deriv ?_
  simp only [covariance_eq_rawMoment,fourthCumulant,Pi.mul_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
