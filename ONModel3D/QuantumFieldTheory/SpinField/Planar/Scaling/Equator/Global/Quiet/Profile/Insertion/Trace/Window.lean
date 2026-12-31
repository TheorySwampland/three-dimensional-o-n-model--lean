module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Size
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two actual reference scales. A fixed wall transfers the
annular counts and the flux. The smaller wall of the divergence
remainder costs at most two powers of the inverse radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State Growth leg leg_sq leg_pos growth_of_contact)
open Selection.Observation.Estimate.Single (leg_le)
open Rigid.Special.Source.Reference (threshold width_bound site_norm trace_integral)
open Threshold (axial_pos)

variable {ν : State} {F : Frame} {C α s v d u : ℝ}

def traceRadius (s : ℝ) := min 1 (exp (s-1)/64)

def traceBudget (C s d : ℝ) := 2*(C*(2*Rigid.Special.Source.Reference.spread s/d))^2

theorem traceRadius_pos (s : ℝ) : 0 < traceRadius s :=
  lt_min one_pos (by positivity)

theorem traceRadius_le (s : ℝ) : traceRadius s ≤ 1 := min_le_left ..

theorem traceBudget_nonneg (C s d : ℝ) : 0 ≤ traceBudget C s d := by
  unfold traceBudget
  positivity

theorem tracePoint_bounds (ht : threshold 64 s ≤ F.t) (hv : |v| ≤ 1) :
    64*traceRadius s ≤ ‖F.position (F.tracePoint s v)‖ ∧
      ‖F.position (F.tracePoint s v)‖ ≤ Rigid.Special.Source.Reference.spread s := by
  rw [position_norm]
  change 64*traceRadius s ≤ ‖Rigid.Special.Source.Reference.site (width (F.t+s-v))‖ / exp F.t ∧
    ‖Rigid.Special.Source.Reference.site (width (F.t+s-v))‖ / exp F.t ≤ Rigid.Special.Source.Reference.spread s
  rw [site_norm,le_div_iff₀ (exp_pos _),div_le_iff₀ (exp_pos _)]
  refine ⟨?_,(width_bound (by decide : 64 ≤ 64) ht hv).2⟩
  have hl : 64*traceRadius s ≤ exp (s-1) := by
    linarith only [show traceRadius s ≤ exp (s-1)/64 from min_le_right ..]
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans (le_trans ?_ (Nat.le_ceil _))
  rw [← exp_add,exp_le_exp]
  linarith only [(abs_le.mp hv).2]

theorem reference_at (a : Growth F.ν α C) (ht : threshold 64 s ≤ F.t)
    (hv : |v| ≤ 1) (hd : 0 < d) (hs : d ≤ traceRadius s) (hr : 2 ≤ d*exp F.t) :
    F.Reference (F.tracePoint s v) ⌊d*exp F.t⌋₊ (traceBudget C s d) := by
  let n := ⌊d*exp F.t⌋₊
  let k := width (F.t+s-v)
  have hn : 2 ≤ n := Nat.le_floor (by simpa using hr)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw := (tracePoint_bounds ht hv).1
  rw [position_norm,le_div_iff₀ (exp_pos _)] at hw
  change 64*traceRadius s*exp F.t ≤ ‖Rigid.Special.Source.Reference.site k‖ at hw
  rw [site_norm] at hw
  have hd' := mul_le_mul_of_nonneg_right hs (exp_pos F.t).le
  have hm : (n:ℝ) ≤ d*exp F.t := Nat.floor_le (by positivity)
  have hk : n ≤ k := Nat.cast_le.mp (by linarith only [hw,hm,hd',hr] : (n:ℝ) ≤ k)
  have hr' : (k:ℝ)/n ≤ 2*Rigid.Special.Source.Reference.spread s/d := by
    rw [div_le_div_iff₀ hn' hd]
    have h₁ : d*exp F.t/2 < n := Nat.div_two_lt_floor (by linarith only [hr])
    have h₂ : (k:ℝ) ≤ Rigid.Special.Source.Reference.spread s*exp F.t := (width_bound (by decide : 64 ≤ 64) ht hv).2
    linarith only [mul_le_mul_of_nonneg_right h₂ hd.le,
      mul_le_mul_of_nonneg_left h₁.le (Rigid.Special.Source.Reference.spread_pos s).le]
  have he := (leg_le a (by omega : 1 ≤ n) hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' a.constant_pos.le)
      (leg_pos a.free k).le)
  have h₃ := pow_le_pow_left₀ (leg_pos a.free n).le he 2
  rw [mul_pow,leg_sq a.free k] at h₃
  change F.Reference (Rigid.Special.Source.Reference.site k) n _
  refine ⟨hn,?_,?_,?_⟩
  · rw [site_norm]
    linarith only [hw,hm,hd',hr]
  · rw [trace_integral a.free]
    exact half_pos (axial_pos a.free k)
  rw [trace_integral a.free,traceBudget]
  exact h₃.trans_eq (by ring)

theorem reference_window (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ {F : Frame} {s v d : ℝ}, F.ν = ν → threshold 64 s ≤ F.t →
      |v| ≤ 1 → 0 < d → d ≤ traceRadius s → 2 ≤ d*exp F.t →
      F.Reference (F.tracePoint s v) ⌊d*exp F.t⌋₊ (traceBudget C s d) := by
  obtain ⟨α,C,a⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  refine ⟨C,a.constant_pos,?_⟩
  intro F s v d he
  exact reference_at (F := F) (α := α) (by rw [he]; exact a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
