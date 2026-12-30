module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the radial labels the conjugate heat acts by a dilation
after a conjugate heat of a different duration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

def bend (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (t : ℝ) : H →L[ℂ] H :=
  (l (log (1+t))).toContinuousLinearEquiv.toContinuousLinearMap.comp (J.push (p t))

def reverse (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (t : ℝ) : H →L[ℂ] H :=
  (J.push (p t)).comp (l (-log (1+t))).toContinuousLinearEquiv.toContinuousLinearMap

theorem bend_apply (t : ℝ) (x : H) :
    bend J l p t x = l (log (1+t)) (J.push (p t) x) := rfl

theorem reverse_apply (t : ℝ) (x : H) :
    reverse J l p t x = J.push (p t) (l (-log (1+t)) x) := rfl

variable (hh : Heats J l p)
include hh

theorem push_dilate (u : ℝ) (ht : 0 ≤ t) (x : H) :
    J.push (p t) (l u x) = l u (J.push (p (exp u * t)) x) := by
  rw [hh.down _ (by positivity), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul]

theorem bend_zero (x : H) : bend J l p 0 x = x := by
  rw [bend_apply, add_zero, Real.log_one, l.zero, J.push_apply, hh.zero, J.twice]
  rfl

theorem reverse_zero (x : H) : reverse J l p 0 x = x := by
  rw [reverse_apply, add_zero, Real.log_one, neg_zero, l.zero, J.push_apply, hh.zero, J.twice]
  rfl

theorem bend_contract (ht : 0 ≤ t) (x : H) : ‖bend J l p t x‖ ≤ ‖x‖ := by
  rw [bend_apply, (l _).norm_map, J.push_apply, J.act.norm_map]
  exact (hh.contract _ ht _).trans_eq (J.act.norm_map _)

theorem bend_injective (ht : 0 ≤ t) : Function.Injective (bend J l p t) := by
  intro x y he
  rw [← sub_eq_zero, ← map_sub, bend_apply, (l _).map_eq_zero_iff,
    J.push_apply, J.act.map_eq_zero_iff] at he
  exact sub_eq_zero.mp (J.act.map_eq_zero_iff.mp (hh.heat_injective ht he))

theorem bend_strong (x : H) : Tendsto (fun t => bend J l p t x) (𝓝[>] 0) (𝓝 x) := by
  have hq : Tendsto (fun t => J.push (p t) x) (𝓝[>] 0) (𝓝 x) := by
    simpa only [Function.comp_def, J.push_apply, J.twice] using
      (J.act.continuous.tendsto _).comp (hh.strong (J.act x))
  have hd : Tendsto (fun t => l (log (1+t)) x) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t => log (1+t)) 0 :=
      ContinuousAt.log (by fun_prop) (by norm_num)
    have he := ((hh.dilation x).tendsto _).comp (hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
    simp only [Function.comp_def, add_zero, Real.log_one, l.zero] at he
    exact he
  refine hd.congr_dist ?_
  have hm := (tendsto_const_nhds (x := x)).dist hq
  rw [dist_self] at hm
  refine hm.congr fun t => ?_
  rw [bend_apply, dist_eq_norm, dist_eq_norm, ← map_sub, (l _).norm_map]

theorem bend_inner (ht : 0 ≤ t) (x y : H) :
    ⟪x, reverse J l p t y⟫_ℂ = ⟪bend J l p t x, y⟫_ℂ := by
  rw [reverse_apply, bend_apply, hh.push_symmetric ht, ← (l (log (1+t))).inner_map_map,
    Heats.dilate_add, add_neg_cancel, l.zero]
  rfl

theorem bend_mul (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    bend J l p s (bend J l p t x) = bend J l p (s+t+s*t) x := by
  rw [bend_apply, bend_apply, bend_apply, push_dilate hh _ hs, Real.exp_log (by positivity),
    hh.push_add (by positivity) ht, Heats.dilate_add,
    ← Real.log_mul (by positivity) (by positivity),
    show (1+s)*(1+t) = 1+(s+t+s*t) by ring, show (1+t)*s+t = s+t+s*t by ring]

theorem bend_reverse (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    bend J l p s (reverse J l p t x) =
      reverse J l p (t/(1+s)) (bend J l p (s/(1+t)) x) := by
  have he : -log (1+t/(1+s)) + log (1+s/(1+t)) = log (1+s) + -log (1+t) := by
    rw [neg_add_eq_sub, ← Real.log_div (by positivity) (by positivity),
      ← sub_eq_add_neg, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [bend_apply, reverse_apply, reverse_apply, bend_apply, hh.push_add hs ht,
    push_dilate hh _ (add_nonneg hs ht), Heats.dilate_add, Heats.dilate_add, he,
    push_dilate hh _ (by positivity), hh.push_add (by positivity) (by positivity),
    Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  rw [show (1+t)⁻¹ * (s+t) = (1+s) * (1+t)⁻¹ * (t/(1+s)) + s/(1+t) by field_simp; ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
