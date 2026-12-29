module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Normalize
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform orbit comparison for the actual finite coupling. Only the field response is bounded by its critical value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Stress.Fixed.Construction
open LayerBridge.Twist
open Length (in_band)
open NonGaussian
open Exclusion.Delete.Single (likelihood_nonneg)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity hiding Contract separate coupled
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm (diagram)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Rotation (separation both)
open Stress.Fixed.Construction.WallGate
open scoped Topology

private theorem twice {δ a b : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1/16)
    (hb : 0 ≤ b) (h : |a-b| ≤ 64 * δ^2 * b) : a ≤ 2*b := by
  have hc : 64 * δ^2 ≤ 1 := by
    linarith only [pow_le_pow_left₀ hδ hs 2]
  linarith only [(le_abs_self _).trans h,mul_le_mul_of_nonneg_right hc hb]

private theorem threshold {γ C : ℝ} (hγ : 0 < γ) (hC : 1 ≤ C) (M : ℕ) :
    ∃ K : ℕ, 3 ≤ K ∧ M ≤ K ∧
      ∀ a b : ℕ, 1 ≤ a → K * a ≤ b → C * ((a : ℝ) / b) ^ γ ≤ 1 / 512 := by
  have hs : Tendsto (fun k : ℕ => C * ((1 : ℝ) / k) ^ γ) atTop (𝓝 0) := by
    have he := ((Real.continuousAt_rpow_const 0 γ (.inr hγ.le)).tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat).const_mul C
    simpa only [Function.comp_def, Real.zero_rpow hγ.ne', mul_zero] using he
  obtain ⟨K, hk, hm, hu⟩ := ((eventually_ge_atTop 3).and
    ((eventually_ge_atTop M).and
      (hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 512))))).exists
  refine ⟨K, hk, hm, fun a b ha hb => ?_⟩
  have hk' : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr
    ((Nat.mul_pos (by omega : 0 < K) ha).trans_le hb)
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ hγ.le) (zero_le_one.trans hC)) hu.le
  rw [div_le_div_iff₀ hb' hk', one_mul, mul_comm]
  exact_mod_cast hb

theorem physical (ht : Current.BoundedTwist) :
    ∃ γ C : ℝ, ∃ K : ℕ, 1 / 2 < γ ∧ 1 ≤ C ∧ 2 ≤ K ∧ ∀ β : Length.Band, Contract β γ C K := by
  obtain ⟨γ, C, M, hγ, hC, _, h⟩ := separation ht
  obtain ⟨K, hK, hM, hs⟩ := threshold (by linarith : 0 < γ) hC M
  refine ⟨γ, 64 * (32 * C) ^ 2, K, hγ, ?_, by omega, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hC))
  intro β x Λ r n a b hr ha hab hn hΛ μ U V A B
  have h₁ := hr.trans ha
  have h₂ : a + 2 ≤ b := by
    have hu := (Nat.mul_le_mul_right a hK).trans hab
    omega
  obtain ⟨hd, hsmall, hc⟩ := h x Λ a b h₁ ((Nat.mul_le_mul_right a hM).trans hab)
  have hb := (in_band β.property).1.le
  have hrsp := Thermal.Infrared.Arm.response_of_critical hc hd hb β.property.2
  have d := diagram hr ha h₂ hn hΛ
  obtain ⟨hl,hr'⟩ := both (Bridge.freeGraph hb Λ) (region Λ A) (region Λ B)
    (region_disjoint hd) hsmall (fun t ht' => by
      rw [Angle.pinField_region,Angle.pinField_region]
      exact hrsp t ht')
  let δ := 32 * (C * ((a:ℝ)/b)^γ)
  have hδ : 0 ≤ δ := hl.nonneg
  have hs' : δ ≤ 1/16 := by unfold δ; linarith only [hs a b h₁ hab]
  have hu : Recovery.Bound δ :=
    Tagged.bound (Arm.normalize (Project.project hδ hs' (weighed δ)))
  have ht' : C * ((a:ℝ)/b)^γ ≤ δ := by
    unfold δ at hδ ⊢
    linarith only [hδ]
  intro u v
  constructor
  · let unit : Shift.Test ∅ ∅ (fun _ _ => 1) :=
      ⟨continuous_const,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    have h' : Arm.Diagram Λ A B ∅ ∅ (move x (cubeWall a)) (move x (cubeWall b)) :=
      ⟨d.left,d.right,Finset.empty_subset _,Finset.empty_subset _,d.src,d.dst,d.src_ne,d.dst_ne,
        d.disjoint,d.sep,d.edge_left,d.edge_right⟩
    have h₀ := compare β hu h' hl hr' (fun t ht => (hrsp t ht).trans ht') u v
      (fun h => Finset.notMem_empty _ (h 0).choose_spec.1)
      (fun h => Finset.notMem_empty _ (h 0).choose_spec.1) unit (fun _ _ => zero_le_one)
    have hn' : 0 ≤ separate β μ u v (fun _ _ => 1) :=
      integral_nonneg fun σ => integral_nonneg fun τ =>
        mul_nonneg (mul_nonneg (likelihood_nonneg (fun _ => hb) u σ)
          (likelihood_nonneg (fun _ => hb) v τ)) zero_le_one
    exact twice hδ hs' hn' h₀
  intro h₁' h₂' F hf hp
  have hp' : 64 * δ ^ 2 = 64 * (32*C) ^ 2 * ((a:ℝ)/b) ^ (2*γ) := by
    rw [show ((a:ℝ)/b) ^ (2*γ) = (((a:ℝ)/b)^γ)^2 by
      rw [mul_comm 2 γ]
      simpa using Real.rpow_mul_natCast (by positivity : 0 ≤ (a:ℝ)/b) γ 2]
    unfold δ
    ring
  rw [← hp']
  exact compare β hu d hl hr' (fun t ht => (hrsp t ht).trans ht') u v h₁' h₂' hf hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
