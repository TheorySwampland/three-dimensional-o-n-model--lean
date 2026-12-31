module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Counter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the unit-hole coefficient by first visiting a
fixed small calibrated aperture and then returning to unit scale.
The bound holds for moving sites and moving logarithmic lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Rate dyadicCost dyadicCost_ge)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ}

theorem return_cost {G : Frame} {a r x l b : ℝ} (h : Cloud.Slice G C a r x l)
    (he : G.ν = ν) (T : Rate ν) (hb : b ∈ Icc l 1) (p : Site) (w : Point 2 → ℝ) :
    |G.correction 1 p w/a - G.correction b p w/a| ≤ counter T C 0 * b^(-(1:ℝ)) := by
  subst ν
  have hp := (exp_pos _).trans_le (h.scale.trans hb.1)
  have hx := (exp_le_exp.mpr (by linarith only [h.sign] : -x ≤ -(x/8))).trans h.error
  have hd := zero_le_one.trans (dyadicCost_ge (one_pos : (0:ℝ) < 1))
  have hj := ((h.chain T).slice hb.1 (le_refl 1)).correction hp hb.2
    le_rfl one_pos h.power p w
  have hk : T.trace C*a + T.noise C*exp (-x) ≤ (|T.trace C| + |T.noise C|)*a := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) h.size.le)
      (mul_le_mul (le_abs_self _) hx (exp_pos _).le (abs_nonneg _))
  rw [abs_sub_comm,← sub_div,abs_div,abs_of_pos h.size,div_le_iff₀ h.size,counter,abs_zero,add_zero]
  refine hj.trans ?_
  rw [mul_right_comm _ _ a,mul_right_comm _ _ a]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hd) (rpow_pos_of_pos hp _).le

theorem unit_charge {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {w : ℕ → Point 2 → ℝ} {p : ℕ → Site} {s : ℝ}
    (h : Cloud.Route u F ν a r x l C φ)
    (hw : Tendsto (fun i => w i ((F i).position (p i))) u (𝓝 s)) :
    ∃ D > (0:ℝ), ∀ᶠ i in u, |(F i).correction 1 (p i) (w i) / a i| ≤ D := by
  obtain ⟨T⟩ := Equator.Quiet.Profile.Insertion.rate h.setup.free
  obtain ⟨j,hj,hj'⟩ := ((h.calibration.coefficient s _ hw 1 one_pos).and
    (eventually_ge_atTop 0)).exists
  let Z := φ j + s * Reference.shiftValue φ 1
  have hc := counter_nonneg T C 0
  refine ⟨counter T C 0 * exp (-j)^(-(1:ℝ)) + (1+|Z|),by positivity,?_⟩
  filter_upwards [hj,h.slice,h.hole.eventually_le_const (exp_pos (-j))] with i hi hh hk
  have hm := return_cost hh (h.setup.state i) T
    ⟨hk,exp_le_one_iff.mpr (neg_nonpos.mpr hj')⟩ (p i) (w i)
  let y (b) := (F i).correction b (p i) (w i) / a i
  have hv := abs_sub_le (y 1) (y (exp (-j))) 0
  have hu := abs_sub_le (y (exp (-j))) Z 0
  rw [sub_zero,sub_zero] at hv hu
  rw [Real.dist_eq] at hi
  exact hv.trans (add_le_add hm (hu.trans (add_le_add hi.le le_rfl)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
