module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Bridge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The dilation orbit of a vector prepared by two positive heats
is differentiable. A fixed dilation suffices after refactoring into
an alternating product with strictly positive lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {x y : H} {s t a b : ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical (Heats)
open Radial (Clock energy orbit)
open Real (exp log)

variable {J : Conjugation H} {p : ℝ → H →L[ℂ] H}

open Radial.Contour (exchange_cell varying reflect)

theorem differentiable_dilation (h : Heats J l p) (hc : Clock U p)
    (ha : 0 < a) (hb : 0 < b) (x : H) :
    DifferentiableAt ℝ (fun t => l t (p a (J.push (p b) x))) 0 := by
  let D := 1 + a*b/4
  let A := a*D/2
  let d := D^2
  let v (t : ℝ) := D * exp (-(t/2))
  let m (t : ℝ) := (v t - 1)/A
  let u (t : ℝ) := exp t * a - A / v t
  let w (t : ℝ) := b - d * m t / v t
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < A := by unfold A; positivity
  have hd : 0 < d := by unfold d; positivity
  have hv (t : ℝ) : 0 < v t := mul_pos hD (Real.exp_pos _)
  have hv₀ : v 0 = D := by simp [v]
  have hm₀ : m 0 = b/(2*D) := by
    unfold m A
    rw [hv₀]
    field_simp
    unfold D
    ring
  have hu₀ : 0 < u 0 := by
    unfold u A
    rw [hv₀,Real.exp_zero,one_mul,show a*D/2/D=a/2 by field_simp]
    exact sub_pos.mpr (half_lt_self ha)
  have hm : 0 < m 0 := by rw [hm₀]; positivity
  have hw₀ : 0 < w 0 := by
    unfold w d
    rw [hm₀,hv₀,show D^2*(b/(2*D))/D=b/2 by field_simp]
    exact sub_pos.mpr (half_lt_self hb)
  have hv' : DifferentiableAt ℝ v 0 := by unfold v; fun_prop
  have hm' : DifferentiableAt ℝ m 0 := (hv'.sub_const _).div_const _
  have hu' : DifferentiableAt ℝ u 0 :=
    ((Real.differentiableAt_exp).mul_const a).sub
      ((differentiableAt_const A).div hv' (hv 0).ne')
  have hw' : DifferentiableAt ℝ w 0 :=
    (((hm'.const_mul d).div hv' (hv 0).ne')).const_sub _
  let L := (l (log d)).toContinuousLinearEquiv.toContinuousLinearMap
  have hx : DifferentiableAt ℝ (fun t => J.push (p (w t)) x) 0 :=
    reflect J (varying hc hw' hw₀ (differentiableAt_const (J.act x)))
  have hy := ((p A).restrictScalars ℝ).differentiableAt.comp (0:ℝ)
    ((L.restrictScalars ℝ).differentiableAt.comp (0:ℝ) hx)
  have hz := varying hc hu' hu₀ (reflect J (varying hc hm' hm (reflect J hy)))
  refine hz.congr_of_eventuallyEq ?_
  filter_upwards [hu'.continuousAt.eventually (lt_mem_nhds hu₀),
    hm'.continuousAt.eventually (lt_mem_nhds hm),hw'.continuousAt.eventually
      (lt_mem_nhds hw₀)] with t hut hmt hwt
  change _ = p (u t) (J.push (p (m t)) (p A (l (log d) (J.push (p (w t)) x))))
  have ht : 1+A*m t = v t := by unfold m; rw [mul_div_cancel₀ _ hA.ne']; ring
  have he : log (d/(v t)^2) = t := by
    unfold d v
    rw [mul_pow,div_mul_eq_div_div,div_self (pow_ne_zero 2 hD.ne'),
      sq,← Real.exp_add,show -(t/2)+ -(t/2)= -t by ring,
      Real.exp_neg,one_div,inv_inv,Real.log_exp]
  rw [h.scale _ _ ha.le,exchange_cell h hA.le (le_of_lt hmt) hd (le_of_lt hwt),
    ht,he,show d*m t/v t+w t=b by unfold w; ring,
    ← h.add _ _ (le_of_lt hut) (div_pos hA (hv t)).le,
    show u t + A/v t = exp t*a by unfold u; ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
