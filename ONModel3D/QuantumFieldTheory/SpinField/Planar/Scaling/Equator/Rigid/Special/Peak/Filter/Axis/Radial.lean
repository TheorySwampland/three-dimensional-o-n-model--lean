module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Bend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Intertwine the finite action on labels with a radial contraction. -/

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

theorem radius_valid (hr : r ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ t) :
    r/(1+t*(1-r)) ∈ Ioc (0:ℝ) 1 := by
  have hz := mul_nonneg ht (sub_nonneg.mpr hr.2)
  exact ⟨div_pos hr.1 (by linarith), (div_le_one (by linarith)).mpr (by linarith [hr.2])⟩

theorem bend_radial (hh : Heats J l p) (ht : 0 ≤ t) (hr : r ∈ Ioc (0:ℝ) 1) (x : H) :
    bend J l p t (radial J l p r x) =
      radial J l p (r/(1+t*(1-r))) (bend J l p (r*t/(1+t*(1-r))) x) := by
  let z := 1+t*(1-r)
  let s := r*t/z
  let u := z*(1-r)/(z+r)
  let v := z*(1+r)/(z+r)
  let m := (1+r/z)^2/(4*(r/z))
  have hr₀ := hr.1
  have hr₁ := sub_nonneg.mpr hr.2
  have hz : 0 < z := by unfold z; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hm : 0 < m := by unfold m; positivity
  have h₁ : 0 ≤ (1-r)/(1+r) := by positivity
  have h₂ : 0 ≤ (1-r/z)/(1+r/z) :=
    div_nonneg (sub_nonneg.mpr (radius_valid hr ht).2) (by positivity)
  have h₃ : 1+s=(1+t)/z := by
    unfold s
    field_simp
    unfold z
    ring
  have h₄ : (1+s)⁻¹*((1-r/z)/(1+r/z)) = u := by
    rw [h₃]
    unfold u
    field_simp
    unfold z
    ring
  have h₅ : 1+u*s=v := by
    unfold u s v
    field_simp
    unfold z
    ring
  have h₆ : v⁻¹*u=(1-r)/(1+r) := by
    unfold u v
    field_simp
  have h₇ : log m + log (1+s) + log v + log v =
      log (1+t) + log ((1+r)^2/(4*r)) := by
    rw [← Real.log_mul hm.ne' (by positivity), ← Real.log_mul (by positivity) hv.ne',
      ← Real.log_mul (by positivity) hv.ne', ← Real.log_mul (by positivity) (by positivity), h₃]
    congr 1
    unfold m v
    field_simp
  have h₈ : (1-r/z)/(1+r/z) + (m*(1+s)*v)⁻¹*s =
      (1+t)⁻¹*(t+(1-r)/(1+r)) := by
    rw [h₃]
    unfold m v s
    field_simp
    unfold z
    ring
  have h₉ : exp (-(log m + log (1+s) + log v)) = (m*(1+s)*v)⁻¹ := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log hm, Real.exp_log (by positivity),
      Real.exp_log hv]
  change bend J l p t (radial J l p r x) = radial J l p (r/z) (bend J l p s x)
  rw [bend_apply, radial_apply, hh.push_add ht h₁, hh.down _ (add_nonneg ht h₁),
    Real.exp_neg, Real.exp_log (by positivity), Heats.dilate_add, radial_apply, bend_apply,
    hh.back _ h₂, Real.exp_neg, Real.exp_log (by positivity), h₄, hh.exchange _ _ hu hs,
    h₅, Heats.dilate_add, Heats.dilate_add, hh.down _ hs, hh.back _ hu, Heats.dilate_add,
    hh.push_add h₂ (by positivity), h₉, Real.exp_neg, Real.exp_log hv, h₆, h₇, h₈]

theorem bend_three (hh : Heats J l p) (x : H) :
    bend J l p 3 (radial J l p (2/3) x) = radial J l p (1/3) (bend J l p 1 x) := by
  have he := bend_radial hh (t := 3) (r := 2/3) (by norm_num) (by norm_num) x
  norm_num at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
