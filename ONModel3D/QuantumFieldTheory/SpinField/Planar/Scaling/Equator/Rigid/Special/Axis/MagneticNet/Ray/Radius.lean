module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rows
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A quiet window contains, near every logarithmic radius, a moving
radius at which each straight arm is paid by the strip. Only the signed
integral of the difference is used, so no time is selected in advance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Loop.Time Loop.Time.Recovery
open Plane (entropy)
open Loop.Probe.Straight (arm)
open Window.Pulse
open scoped Topology

/-- Conditions that hold late for each fixed index hold along some slowly growing index. -/
theorem slow_index {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ i in atTop, P n i) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ i in atTop, P (k i) i := by
  classical
  let Q (i n : ℕ) : Prop := ∀ m ≤ n, P m i
  refine ⟨fun i => Nat.findGreatest (Q i) i, tendsto_atTop.mpr fun n => ?_, ?_⟩
  · filter_upwards [(eventually_all_finite (finite_Iic n)).mpr fun m _ => h m,
      eventually_ge_atTop n] with i hi hn
    exact Nat.le_findGreatest hn fun m hm => hi m hm
  · filter_upwards [h 0] with i hi
    have h₀ : Q i 0 := fun m hm => by rwa [Nat.le_zero.mp hm]
    exact Nat.findGreatest_spec (P := Q i) (Nat.zero_le i) h₀ _ le_rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p c γ : ℝ} {t : ℕ → ℝ}

private theorem secant (hν : IsFreeBoundaryState betaChi ν) (u : ℝ) {v w : ℝ}
    (hv : 0 < v) (hw : v ≤ w) : arm (entropy ν) w u ≤ arm (entropy ν) v u := by
  have hs := Plane.strip hν
  exact (OrderedArm.of_concave (e := fun v => Tube.arm (entropy ν) v u) (by simp [Tube.arm])
    (Tube.arm_mono hs u) (Tube.arm_concave hs u)).secant hv (hv.trans_le hw) hw

private theorem point (h : Calm (entropy ν) α p c γ t) (hν : IsFreeBoundaryState betaChi ν)
    (s : ℝ) {δ : ℝ} (hd : 0 < δ) (h₁ : δ ≤ 1) :
    ∃ j : ℕ, Drift.span j ≤ δ ∧ ∀ᶠ i in atTop, ∃ y ∈ Icc s (s+δ),
      gap (entropy ν) j (t i + y) ≤ δ := by
  obtain ⟨C,_,hc⟩ := h.signed hν (|s|+1) (by positivity)
  have hr : Tendsto (fun j : ℕ => C * exp (-(γ/3)*j)) atTop (𝓝 0) := by
    have hg := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (div_pos h.gamma three_pos))
    simpa only [Function.comp_def,neg_mul,mul_zero] using hg.const_mul C
  obtain ⟨j,hj,hj',hi⟩ := (hc.and (((Drift.span_tendsto.mono_right
    nhdsWithin_le_nhds).eventually_le_const hd).and
      (hr.eventually_lt_const (show 0 < δ*δ by positivity)))).exists
  refine ⟨j,hj',?_⟩
  filter_upwards [hj] with i ha
  by_contra! hn
  have hb := ha s (s+δ) (by linarith only [neg_abs_le s]) (le_add_of_nonneg_right hd.le)
    (add_le_add (le_abs_self s) h₁)
  have hw : IntervalIntegrable (fun y => gap (entropy ν) j (t i+y)) volume s (s+δ) := by
    simpa only [add_sub_cancel_left] using (integral_of_weighted h.alpha
      (gap_weighted hν h.alpha j 0) (t i+s) (t i+(s+δ))).comp_add_left (t i)
  have hm := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd.le)
    (intervalIntegrable_const (c := δ)) hw fun y hy => (hn y hy).le
  rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at hm
  exact (hm.trans ((le_abs_self _).trans hb)).not_gt hi

/-- At one moving radius the strip pays for all positive arm lengths. -/
theorem exists_radius (h : Calm (entropy ν) α p c γ t) (hν : IsFreeBoundaryState betaChi ν)
    (s : ℝ) : ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 s) ∧ ∀ v > (0:ℝ), ∀ ε > (0:ℝ),
      ∀ᶠ i in atTop, arm (entropy ν) v (t i + x i) ≤ pairLog (entropy ν) (t i + x i) + ε := by
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have h₁ (n : ℕ) : δ n ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left n.cast_nonneg)
  have hl : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose j hj hi using fun n => point h hν s (hd n) (h₁ n)
  obtain ⟨k,hk,hp⟩ := slow_index hi
  classical
  let x (i : ℕ) := if hy : ∃ y ∈ Icc s (s+δ (k i)), gap (entropy ν) (j (k i)) (t i+y) ≤ δ (k i)
    then hy.choose else s
  have hx : ∀ᶠ i in atTop, x i ∈ Icc s (s+δ (k i)) ∧
      gap (entropy ν) (j (k i)) (t i+x i) ≤ δ (k i) := by
    filter_upwards [hp] with i hy
    simp only [x,dite_eq_left hy]
    exact hy.choose_spec
  have hδ := hl.comp hk
  refine ⟨x,?_,fun v hv ε he => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_apply,add_zero] using hδ.const_add s) (hx.mono fun _ h => h.1.1)
      (hx.mono fun _ h => h.1.2)
  · filter_upwards [hx,hδ.eventually_le_const hv,hδ.eventually_le_const he] with i hi hu hu'
    have hm := secant hν (t i+x i) (Drift.span_mem (j (k i))).1 ((hj (k i)).trans hu)
    have hg := hi.2
    have hd' : δ (k i) ≤ ε := hu'
    unfold gap at hg
    linarith only [hm,hg,hd']

/-- Along any ultrafilter the limiting arm at the selected radius has slope at most the strip limit. -/
theorem arm_rate (h : Calm (entropy ν) α p c γ t) (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {s z : ℝ}
    (hz : Lower.StripLimit (entropy ν) t U s z) :
    ∃ (x : ℕ → ℝ) (e : ℝ → ℝ), Tendsto x U (𝓝 s) ∧ Lower.ArmLimit (entropy ν) t U x e ∧
      ∀ v > (0:ℝ), e v ≤ v*z := by
  obtain ⟨x,hx,hh⟩ := exists_radius h hν s
  obtain ⟨e,_,_,he⟩ := Lower.arm_limit hν (fun i => t i+x i) U
  have hx' := hx.mono_left hU
  refine ⟨x,e,hx',he,fun v hv => ?_⟩
  refine (div_le_iff₀' hv).mp (le_of_forall_pos_le_add fun ε hε => ?_)
  exact le_of_tendsto_of_tendsto ((he hv _ tendsto_const_nhds).div_const v)
    ((hz x hx').add_const ε) (hU (hh v hv ε hε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray
