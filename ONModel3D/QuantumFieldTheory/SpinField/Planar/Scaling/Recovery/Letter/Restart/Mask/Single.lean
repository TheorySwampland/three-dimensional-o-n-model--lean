module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Pass.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Single
import Mathlib.Tactic.Linarith

/-! Removing the central coefficient perturbs one conditional mean
by only one block weight. The same amplitude still calibrates all
main and auxiliary slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask

open MeasureTheory StatisticalMechanics Filter Critical Scaling Layer.Match
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open NonGaussian (betaChi)
open Stress (ConformalLaw)
open scoped Topology
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

variable {ν : State} {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {Δ lo ξ : ℝ} {l m : ℕ}

theorem average_erase (w : Site → ℝ) (F : Site → ℝ) (m : ℕ) :
    (∑ i ∈ box m, weight w i * F i) - (∑ i ∈ box m, w i * F i) = -(w 0 * F 0) := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 0 (by simp [mem_box_norm])]
  · simp [weight]
  intro i _ hi
  simp [weight,hi]

theorem vector_bound (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (Δ : ℝ)
    {W : ℝ}
    (hw : ∀ d k, k ∈ box m →
      |Stair.coefficient m (Tag.menu ψ f) g d k| ≤ W/(width m:ℝ)^3)
    {Q : Sensor (A × Tag.Bits) 0 l} (hq : Tag.Aligned l Q.read) (σ : Ω) :
    let z := (width m:ℝ)^Δ
    ‖vector ψ f g m z Q 0 σ - Noise.vector ψ f g m z Q 0 σ‖ ≤ Noise.height |W| Δ m := by
  intro z
  refine (pi_norm_le_iff_of_nonneg (by unfold Noise.height; positivity :
    0 ≤ Noise.height |W| Δ m)).mpr fun d => ?_
  have hz : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h₀ := hw d 0 (by simp [mem_box_norm])
  have h₁ := h₀.trans (div_le_div_of_nonneg_right (le_abs_self W) (by positivity))
  rw [Pi.sub_apply,Real.norm_eq_abs]
  unfold vector Noise.vector Noise.average coefficient coarse blend Layer.Match.place
  rw [average_erase,abs_neg,abs_mul,abs_mul,abs_of_nonneg hz]
  exact mul_le_mul h₁ (mul_le_of_le_one_right hz (hq.marker.bound _ _))
    (mul_nonneg hz (abs_nonneg _)) (div_nonneg (abs_nonneg W) (by positivity))

private theorem two_square {X Y Z : Ω → Normalize.Slot (Option I × Fin 2) J → ℝ}
    {b h : ℝ} (hy : Continuous Y) (hz : Continuous Z)
    (hh : ∀ σ, ‖X σ - Y σ‖ ≤ h) (hlo : 0 < lo) (hb : lo ≤ b)
    (he : (lo⁻¹*h)^2 ≤ ξ/4)
    (hv : (∫ σ, ‖b⁻¹ • Y σ - Z σ‖^2 ∂ν.toMeasure) ≤ ξ/4) :
    (∫ σ, ‖b⁻¹ • X σ - Z σ‖^2 ∂ν.toMeasure) ≤ ξ := by
  have hi := (((hy.const_smul b⁻¹).sub hz).norm.pow 2).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hi₁ : Integrable (fun σ => 2 * ‖b⁻¹ • Y σ - Z σ‖^2) ν.toMeasure := hi.const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const (2*(lo⁻¹*h)^2)).add hi₁) (.of_forall fun σ => ?_)).trans ?_
  · have hp : ‖b⁻¹ • X σ - b⁻¹ • Y σ‖ ≤ lo⁻¹*h := by
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hlo.le.trans hb))]
      exact mul_le_mul (inv_anti₀ hlo hb) (hh _) (norm_nonneg _) (inv_nonneg.mpr hlo.le)
    have hu := dist_triangle (b⁻¹ • X σ) (b⁻¹ • Y σ) (Z σ)
    simp only [dist_eq_norm] at hu
    have hu' := hu.trans (add_le_add hp le_rfl)
    exact (pow_le_pow_left₀ (norm_nonneg _) hu' 2).trans
      (by rw [Pi.add_apply]; linarith only [sq_nonneg (lo⁻¹*h - ‖b⁻¹ • Y σ - Z σ‖)])
  rw [integral_add' (integrable_const _) hi₁,integral_const,probReal_univ,one_smul,
    integral_const_mul]
  linarith only [he,hv]

theorem erase (ψ : RealTest) (f : I → RealTest) (g : J → RealTest)
    (hlo : 0 < lo) (hΔ : Δ < 3) (hξ : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
    ∀ {l : ℕ} {A : Type} [Fintype A] {Q : Sensor (A × Tag.Bits) 0 l}
      {b : ℝ} {Z : Ω → Normalize.Slot (Option I × Fin 2) J → ℝ},
      Tag.Aligned l Q.read → lo ≤ b → Continuous Z →
      (∫ σ, ‖b⁻¹ • Noise.vector ψ f g m z Q 0 σ - Z σ‖^2 ∂ν.toMeasure) ≤ ξ/4 →
      (∫ σ, ‖b⁻¹ • vector ψ f g m z Q 0 σ - Z σ‖^2 ∂ν.toMeasure) ≤ ξ := by
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) g
  have hh := ((height_limit |W| hΔ).const_mul lo⁻¹).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  filter_upwards [hh.eventually_le_const (by positivity : 0 < ξ/4)] with m hm
  intro z l B _ Q b Z hq hb hz hv
  exact two_square (Noise.average_continuous hq.vector.continuous ..) hz
    (vector_bound ψ f g Δ (hw m) hq) hlo hb hm hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask
end
