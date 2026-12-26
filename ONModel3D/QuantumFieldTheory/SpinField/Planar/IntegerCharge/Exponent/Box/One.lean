module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import Mathlib.Tactic.Ring

/-! Keep the remote pair at a single site. The diagonal lower bound
on the sampled box absorbs the uniform error in the local estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open NonGaussian Scaling Scaling.Collision Split Triple Filter
open Fusion (Slope)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {ρ : Slope} {H K : ℝ}

theorem one (h : Magnetic ν S z μ Δ) (hr : Ready ρ ν H K) (ht : Transfer ρ ν K) :
    One ρ ν H := by
  obtain ⟨c,hc,hl⟩ := Triple.lower h
  obtain ⟨δ,hδ,hδ'⟩ := ht
  let ε := δ*c/2
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,ht⟩ := hδ' ε hε
  refine ⟨ε/C, div_pos hε hC, ?_⟩
  filter_upwards [ht] with i hi
  obtain ⟨Y,hY,hbox,hpay⟩ := hi
  intro hrec j hij x hx
  have hd : δ * vol i * (c * (amp ν j)^2) ≤ ∑ y ∈ Y, U ν x x y y := by
    refine (mul_le_mul_of_nonneg_right hY (by positivity : 0 ≤ c * (amp ν j)^2)).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun y hy =>
      hl hij hx (Critical.Cut.box_subset (by omega) (hbox hy))
  have hp := hpay (hr.first hij hrec hx)
  have hi := rate_pos h.free i
  have hs : rate ν i * single ν i j = (amp ν j)^2 := mul_div_cancel₀ _ hi.ne'
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀' hC]
  apply le_of_add_le_add_right (b := ε * (vol i)^2 * single ν i j)
  apply (mul_le_mul_iff_right₀ hi).mp
  calc
    _ = vol i * (δ * vol i * (c * (amp ν j)^2)) := by rw [← hs]; unfold ε; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hd (vol_pos i).le).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
