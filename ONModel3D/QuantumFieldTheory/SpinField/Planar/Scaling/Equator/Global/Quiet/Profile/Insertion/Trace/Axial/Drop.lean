module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Step
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone.Drop
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The free axial dot product loses at most a constant times
one inverse lattice length per step, relative to either endpoint.
The logarithmic drop lies between the two relative drops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial

open NonGaussian Real MeasureTheory
open Threshold (axial axial_pos axial_antitone)
open Window.Ramp.Budget.Plan.Scale (State leg_sq growth_of_contact)
open Selection.Observation.Estimate.Single (leg_le)

variable {ν : State} {n : ℕ} {x y : ℝ}

def drop (ν : State) (n : ℕ) := log (axial ν n) - log (axial ν (n+1))

def price (ν : State) (D : ℝ) :=
  ∀ n : ℕ, 2 ≤ n → (axial ν n - axial ν (n+1))/axial ν (n+1) ≤ D / n

private theorem earlier (hν : IsFreeBoundaryState betaChi ν) (k r : ℕ) (hr : k+r ≤ n) :
    (r:ℝ) * (axial ν n - axial ν (n+1)) ≤ axial ν k := by
  have h (i : ℕ) (hi : i ∈ Finset.range r) :
      axial ν n - axial ν (n+1) ≤ axial ν (k+i) - axial ν (k+(i+1)) := by
    rw [← Nat.add_assoc]
    exact Threshold.Cone.axial_drop_antitone hν (by have := Finset.mem_range.mp hi; omega)
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Finset.sum_range_sub' (fun i => axial ν (k+i)),Nat.add_zero] at ht
  exact ht.trans (sub_le_self _ (axial_pos hν _).le)

theorem priced (hν : IsFreeBoundaryState betaChi ν) :
    ∃ D > (0:ℝ), price ν D := by
  obtain ⟨α,C,a⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  have hc := a.constant_pos
  refine ⟨3 * (C * 4)^2, by positivity, fun n hn => ?_⟩
  let k := n/2
  have hk : 1 ≤ k := by unfold k; omega
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : ((n+1:ℕ):ℝ)/k ≤ 4 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
    exact_mod_cast (show n+1 ≤ 4*k by unfold k; omega)
  have hh := (leg_le a hk (show k ≤ n+1 by unfold k; omega)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hc.le) (Real.sqrt_nonneg _))
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (axial_pos hν k).le,mul_pow,leg_sq hν] at hu
  have hm : (n:ℝ) ≤ 3*k := by exact_mod_cast (show n ≤ 3*k by unfold k; omega)
  have hb := earlier (n := n) hν k k (by unfold k; omega)
  rw [div_le_div_iff₀ (axial_pos hν _) hn']
  linarith only [hb,hu,mul_le_mul_of_nonneg_right hm
    (sub_nonneg.mpr (axial_antitone hν (Nat.le_succ n)))]

theorem log_bracket (hx : 0 < x) (hy : 0 < y) :
    (x-y)/x ≤ log x - log y ∧ log x - log y ≤ (x-y)/y := by
  have h₁ := log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at h₁
  rw [log_div hy.ne' hx.ne'] at h₂
  rw [sub_div,sub_div,div_self hx.ne',div_self hy.ne']
  exact ⟨by linarith only [h₂],h₁⟩

theorem price.bounds {D : ℝ} (p : price ν D) (hν : IsFreeBoundaryState betaChi ν)
    (hn : 2 ≤ n) {m : ℕ} (hm : m = n ∨ m = n+1) :
    0 ≤ drop ν n ∧ drop ν n ≤ D/n ∧
      |(axial ν n - axial ν (n+1))/axial ν m - drop ν n| ≤ (D/n)^2 := by
  let x := axial ν n
  let y := axial ν (n+1)
  have hx : 0 < x := axial_pos hν _
  have hy : 0 < y := axial_pos hν _
  have ha : y ≤ x := axial_antitone hν (Nat.le_succ n)
  have hb := log_bracket hx hy
  have he : (x-y)/y ≤ D/n := p n hn
  have hg : (x-y)/y - (x-y)/x ≤ (D/n)^2 := by
    have hl := sub_nonneg.mpr ha
    have ht : (x-y)/x ≤ (x-y)/y := div_le_div_of_nonneg_left hl hy ha
    rw [show (x-y)/y - (x-y)/x = (x-y)/x * ((x-y)/y) by field_simp,sq]
    exact mul_le_mul (ht.trans he) he (by positivity) ((by positivity : 0 ≤ (x-y)/y).trans he)
  refine ⟨sub_nonneg.mpr (log_le_log hy ha),hb.2.trans he,?_⟩
  change |(x-y)/axial ν m - (log x - log y)| ≤ _
  rcases hm with rfl|rfl
  · rw [abs_of_nonpos (sub_nonpos.mpr hb.1)]
    change -((x-y)/x - (log x - log y)) ≤ _
    linarith only [hg,hb.2]
  rw [abs_of_nonneg (sub_nonneg.mpr hb.2)]
  change (x-y)/y - (log x - log y) ≤ _
  linarith only [hg,hb.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial
end
