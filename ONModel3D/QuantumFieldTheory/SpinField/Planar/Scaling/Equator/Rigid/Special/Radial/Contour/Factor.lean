module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Put the moving label into a second chart with a constant
dilation. The three heat lengths in this chart are strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour

open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical
open Real (log exp)
open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {a s t u b : ℝ}

variable {r : ℝ}

def lower (a r t : ℝ) := a*((5-r)/(6-5*t)-1/4)
def middle (a r t : ℝ) := (6-5*t)/(r*a)
def upper (r t : ℝ) := (r*(2-t)-4)/(r*(6-5*t))

structure Fits (r t : ℝ) : Prop where
  radius : 0 < r
  first : 0 < 2-t
  second : 0 < 6-5*t
  small : r*(2-t) > 4
  large : 6-5*t < 4*(5-r)

theorem fits (ht : t ∈ Icc (0:ℝ) 1) : ∃ r, Fits r t := by
  have h₁ : 0 < 2-t := by linarith [ht.2]
  have h₂ : 0 < 6-5*t := by linarith [ht.2]
  have h₃ : 4/(2-t) < (14+5*t)/4 := (div_lt_iff₀ h₁).mpr (by nlinarith [ht.2,ht.1])
  obtain ⟨r,hr,hr'⟩ := exists_between h₃
  exact ⟨r,lt_trans (by positivity) hr,h₁,h₂,(div_lt_iff₀ h₁).mp hr,by linarith⟩

theorem Fits.nearby (h : Fits r t) : ∀ᶠ s in 𝓝 t, Fits r s := by
  filter_upwards [((show Continuous (fun s : ℝ => 2-s) by fun_prop).tendsto t).eventually_const_lt h.first,
    ((show Continuous (fun s : ℝ => 6-5*s) by fun_prop).tendsto t).eventually_const_lt h.second,
    ((show Continuous (fun s : ℝ => r*(2-s)) by fun_prop).tendsto t).eventually_const_lt h.small,
    ((show Continuous (fun s : ℝ => 6-5*s) by fun_prop).tendsto t).eventually_lt_const h.large]
    with s hs hs' hu hu' using ⟨h.radius,hs,hs',hu,hu'⟩

theorem Fits.lower_pos (h : Fits r t) (ha : 0 < a) : 0 < lower a r t := by
  refine mul_pos ha (sub_pos.mpr ((lt_div_iff₀ h.second).mpr ?_))
  linarith [h.large]

theorem Fits.middle_pos (h : Fits r t) (ha : 0 < a) : 0 < middle a r t :=
  div_pos h.second (mul_pos h.radius ha)

theorem Fits.upper_pos (h : Fits r t) : 0 < upper r t :=
  div_pos (sub_pos.mpr h.small) (mul_pos h.radius h.second)

theorem factor (h : Heats J l p) (ha : 0 < a) (hr : Fits r t) (x : H) :
    wave J l p a x t =
      p (lower a r t) (J.push (p (middle a r t))
        (l (log (r^2*a/4)) (p (upper r t) x))) := by
  have h₁ := hr.first
  have h₂ := hr.second
  have h₃ := hr.radius
  let d := r^2*a/4
  have hd : 0 < d := by unfold d; positivity
  have hm := hr.middle_pos ha
  have hu := hr.upper_pos
  have ht : 0 < d * upper r t := mul_pos hd hu
  have he : l (log d) (p (upper r t) x) = p (d * upper r t) (l (log d) (J.push (p 0) x)) := by
    rw [h.scale _ _ hu.le,Real.exp_log hd,J.push_apply,h.zero,J.twice]
  let v := r*(2-t)/4
  have hv : 0 < v := by unfold v; positivity
  have ev : 1 + d * upper r t * middle a r t = v := by
    unfold v d upper middle
    field_simp
    ring_nf
    field_simp [show 6 - t * 5 ≠ 0 by linarith only [h₂]]
    ring
  have el : d / v^2 = scale a t := by
    unfold v d scale
    field_simp
  have em : d * middle a r t / v = last t := by
    unfold v d middle last
    field_simp
    ring
  have ea : lower a r t + d * upper r t / v = front a t - a/4 := by
    unfold v d lower upper front
    field_simp
    ring
  change _ = p _ (J.push (p _) (l (log d) (p _ x)))
  rw [he,exchange_cell h ht.le hm.le hd le_rfl,ev,el,em,add_zero,
    ← h.add _ _ (hr.lower_pos ha).le (div_pos ht hv).le,ea,wave]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour
end
