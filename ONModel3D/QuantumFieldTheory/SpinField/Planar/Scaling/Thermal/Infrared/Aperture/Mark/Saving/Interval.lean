module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform estimates on integer radii in one mass window. The
same exponent margin and comparison constant work for the ordinary
box sums, the relative charge, the axial charge and its box sum. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving

open StatisticalMechanics.PhaseDiagram
open NonGaussian Thermal.Length
open NonGaussian.Threshold (boxDensity)
open Critical (pointDecayConstant pointDecayConstant_pos)

structure Interval (D η C : ℝ) : Prop where
  margin : 0 < η
  small : η ≤ 1/4
  one : 1 ≤ C
  powers : Length.Return.Powers D η C
  strict : Strict D η C
  density : Density D C⁻¹
  upper : ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ R : ℕ, 1 ≤ R → (R:ℝ)*m β ≤ D →
    Critical.Drop.axial (XY.freeState β) R ≤ C * boxDensity (XY.freeState β) R
  charge : ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ R : ℕ, 1 ≤ R → (R:ℝ)*m β ≤ D →
    axialMass β R ≤ C * Charge.mass (XY.freeState β) R ∧
    Charge.mass (XY.freeState β) R ≤ C * axialMass β R ∧
    Charge.Regular (Charge.mass (XY.freeState β)) (2*η) C R

variable {D η α δ C K L c : ℝ}

private theorem weaker (h : Length.Return.Powers D η C)
    (hC : 0 < C) (hk : C ≤ K) (hδ : δ ≤ η) : Length.Return.Powers D δ K := by
  intro β hb r R hr hrR hw
  obtain ⟨ha,hb',hc,hd⟩ := h β hb r R hr hrR hw
  have hK := hC.trans_le hk
  have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hh : 1 ≤ (R:ℝ)/r := (one_le_div hx).mpr (Nat.cast_le.mpr hrR)
  have hl : (r:ℝ)/R ≤ 1 := (div_le_one hy).mpr (Nat.cast_le.mpr hrR)
  have hi : K⁻¹ ≤ C⁻¹ := (inv_le_inv₀ hK hC).mpr hk
  refine ⟨le_trans ?_ ha,hb'.trans ?_,le_trans ?_ hc,hd.trans ?_⟩
  · exact mul_le_mul hi (Real.rpow_le_rpow_of_exponent_le hh (by linarith only [hδ]))
      (by positivity) (by positivity)
  · exact mul_le_mul hk (Real.rpow_le_rpow_of_exponent_le hh (by linarith only [hδ]))
      (by positivity) hK.le
  · exact mul_le_mul hi (Real.rpow_le_rpow_of_exponent_ge (by positivity) hl
      (by linarith only [hδ])) (by positivity) (by positivity)
  exact mul_le_mul hk (Real.rpow_le_rpow_of_exponent_ge (by positivity) hl
    (by linarith only [hδ])) (by positivity) hK.le

private theorem strict_weaker (h : Strict D α L) (hL : 0 < L) (hk : L ≤ K)
    (hδ : δ ≤ α) : Strict D δ K := by
  intro β hb r R hr hrR hw
  have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hh : 1 ≤ (R:ℝ)/r := (one_le_div hx).mpr (Nat.cast_le.mpr hrR)
  exact (h β hb r R hr hrR hw).trans (mul_le_mul hk
    (Real.rpow_le_rpow_of_exponent_le hh (sub_le_sub_left hδ _))
    (by positivity) (hL.trans_le hk).le)

theorem interval_of_strict (hd : Density D c) (hc : 0 < c)
    (hη : 0 < η) (he : η ≤ 1/4) (hC : 1 ≤ C) (hp : Length.Return.Powers D η C)
    (hα : 0 < α) (hL : 0 < L) (hs : Strict D α L) :
    ∃ δ K : ℝ, Interval D δ K := by
  let δ := min η α
  have hδ : 0 < δ := lt_min hη hα
  have h₁ : δ ≤ η := min_le_left ..
  have h₂ : δ ≤ α := min_le_right ..
  obtain ⟨U,hU,hu⟩ := susceptibility hδ hL (strict_weaker hs hL le_rfl h₂)
  let K := C + L + c⁻¹ + pointDecayConstant + 125 + 125*U
  have hi : 0 < c⁻¹ := inv_pos.mpr hc
  have hm := pointDecayConstant_pos
  have hk : C ≤ K := by unfold K; linarith
  have hK := zero_lt_one.trans_le (hC.trans hk)
  have hq : K⁻¹ ≤ c := (inv_le_comm₀ hK hc).mpr (by unfold K; linarith)
  refine ⟨δ,K,hδ,h₁.trans he,hC.trans hk,weaker hp (zero_lt_one.trans_le hC) hk h₁,
    strict_weaker hs hL (by unfold K; linarith) h₂,?_,?_,?_⟩
  · intro β hb R hR hw
    refine (mul_le_mul_of_nonneg_right hq ?_).trans (hd β hb R hR hw)
    exact div_nonneg (positive (in_band hb) _).le (by positivity)
  · intro β hb R hR _
    refine (Record.Axis.regular_upper (free_regular (in_band hb)) hR).trans
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) ?_)
    exact div_nonneg (positive (in_band hb) _).le (by positivity)
  intro β hb R hR hw
  obtain ⟨hl,hu',hr⟩ := hu β hb R hR hw
  have hy : 0 ≤ Charge.mass (XY.freeState β) R :=
    Finset.sum_nonneg fun x _ => (Ratio.kernel_pos (in_band hb).1 x).le
  refine ⟨hl.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) hy),
    hu'.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (axialMass_nonneg ..)),?_⟩
  intro r hr' hrR
  exact (hr r hr' hrR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)) hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving
