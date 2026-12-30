module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far.Info
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Splits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! A polynomial increase in the panel precision still leaves a
sixth-power decay in the distance measured in mass units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far

open Filter MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum twoPoint)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites through_add_real)
open Equator.Window Equator.Window.Bridge
open Equator.Window.Ramp (Panel Label truth sites)
open Equator.Prior.Sheet (Thin window window_core cube_mono)
open Detect (Row Coupling coupling_pos)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β C D E γ N M H Q : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {r n m : ℕ} {c d : Site} {Λ S U V : Finset Site} {L R : Panel}

open Detect.Window.Ramp.Shell (Origin)
open scoped Topology

private theorem power (k e : ℕ) : ∀ᶠ u : ℝ in atTop,
    Real.exp (-u) ≤ 1 / (2 * (1+u)^k)^e := by
  have h₁ : Tendsto (fun u : ℝ => 1+u) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have h₂ : Tendsto (fun u : ℝ => (2:ℝ)^e * Real.exp 1 *
      ((1+u)^(k*e) * Real.exp (-(1+u)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k*e)).comp h₁).const_mul (2^e * Real.exp 1)
  filter_upwards [eventually_ge_atTop (0:ℝ),h₂.eventually_le_const zero_lt_one] with u hu h
  rw [le_div_iff₀ (by positivity),mul_pow,← pow_mul]
  refine (le_of_eq ?_).trans h
  rw [show -u = 1 + -(1+u) by ring,Real.exp_add]
  ring

private theorem loss_mono {p q t : ℝ} (hh : 1 ≤ H) (hp : p ≤ q) (hQ : 0 ≤ Q) (ht : Q ≤ t) :
    loss C D M m H p Q ≤ loss C D M m H q t := by
  unfold loss cost
  gcongr

def Charge (o : Origin) (x : ℝ) (m : ℕ) (H Q u : ℝ) :=
  o.d.limit x + o.d.limit x +
    loss o.A o.E ((2*x)^(96*o.d.p)) m H (Real.exp (-u)) Q

def Affordable (o : Origin) (Q Z C u : ℝ) : Prop :=
  ∃ (x : ℝ) (m : ℕ) (H : ℝ), Z ≤ x ∧ 1 ≤ x ∧ 1 ≤ H ∧
    Scale o.E o.A o.γ (2*x) ((2*x)^(96*o.d.p)) m ∧ Charge o x m H Q u ≤ C / (1+u)^6

private theorem limits (o : Origin) {k : ℕ} (hk : 6 ≤ (k:ℝ)*o.d.α) (u : ℝ) (hu : 0 ≤ u) :
    (1+u)^6 ≤ ((1+u)^k)^o.d.α ∧ (1+u)^6 ≤ 2 * (1+u)^k := by
  have h₁ : 1 ≤ 1 + u := le_add_of_nonneg_right hu
  have h₂ : (1+u)^6 ≤ ((1+u)^k)^o.d.α := by
    rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num; exact hk)
  exact ⟨h₂,h₂.trans ((Real.rpow_le_self_of_one_le (one_le_pow₀ h₁) o.d.small).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num)))⟩

theorem charge (o : Origin) (hQ : 0 ≤ Q) (Z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → Affordable o Q Z C u := by
  let k := ⌈6/o.d.α⌉₊
  have hk : 6 ≤ (k:ℝ)*o.d.α := (div_le_iff₀ o.d.pos).mp (Nat.le_ceil _)
  have hk' : k ≠ 0 := by intro h; rw [h] at hk; norm_num at hk
  let x := fun u : ℝ => (1+u)^k
  let N := fun u => 2*x u
  have hx : Tendsto x atTop atTop :=
    (tendsto_pow_atTop hk').comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hN : Tendsto N atTop atTop := hx.const_mul_atTop (by norm_num)
  let B := 2 * (1024 * o.d.C ^ 2) + 1
  have he : ∀ᶠ u : ℝ in atTop, Affordable o Q Z B u := by
    filter_upwards [eventually_ge_atTop (0:ℝ),hx.eventually_ge_atTop Z,hx.eventually_ge_atTop 1,
      hN.eventually_ge_atTop Q,power k (exponent o.d.p (1+1)),
      hN.eventually (Detect.Window.Bridge.powers_order o.calibration.base o.d.p 1 1 zero_le_one)]
      with u hu hz h₁ h₂ hp hw
    obtain ⟨m,H,hh,s,hl⟩ := hw
    rw [pow_one] at hl
    have ha := (loss_mono (C := o.A) (D := o.E) (M := N u^(96*o.d.p)) (m := m)
      hh hp hQ h₂).trans hl
    obtain ⟨hc,hd⟩ := limits o hk u hu
    have h₃ : o.d.limit (x u) ≤ 1024 * o.d.C ^ 2 / (1+u)^6 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    refine ⟨x u,m,H,hz,h₁,hh,s,?_⟩
    refine (add_le_add (add_le_add h₃ h₃) (ha.trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) hd))).trans_eq ?_
    unfold B
    ring
  obtain ⟨u₀,h₀⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop (0:ℝ)))
  obtain ⟨⟨x₀,m,H,hz,hx₀,hh,s,_⟩,hu₀⟩ := h₀ u₀ le_rfl
  let L := |Charge o x₀ m H Q 0|
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨max B (L * (1+u₀)^6),hb.trans (le_max_left ..),fun u hu => ?_⟩
  rcases le_total u₀ u with h|h
  · obtain ⟨x,m,H,hz,h₁,hh,s,hl⟩ := (h₀ u h).1
    exact ⟨x,m,H,hz,h₁,hh,s,hl.trans (div_le_div_of_nonneg_right (le_max_left ..)
      (by positivity))⟩
  have ht : Charge o x₀ m H Q u ≤ L := by
    refine le_trans ?_ (le_abs_self _)
    exact add_le_add le_rfl (loss_mono hh (Real.exp_le_exp.mpr (neg_le_neg hu)) hQ le_rfl)
  refine ⟨x₀,m,H,hz,hx₀,hh,s,ht.trans ?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl h) _) (abs_nonneg _)) (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far
end
