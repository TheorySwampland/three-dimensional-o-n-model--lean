module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Definition
import Mathlib.Tactic.Linarith

/-! # A fixed physical annulus

For mesh at most one eighth the whole lattice band lies between
sup radii three and nine. One choice of report works in both orders. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel

open Critical Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window StatisticalMechanics
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ℕ → ProbabilityMeasure Ω} {a : ℕ → Spacing} {A B : ℕ → Finset Site}

theorem band_inside {b : Spacing} (hb : b.val ≤ 1/8) :
    (band b : Set Site) ⊆ Planar.Recovery.location b ⁻¹'
      {x : Point 2 | 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 9} := by
  intro x hx
  obtain ⟨hu,hl⟩ := Finset.mem_sdiff.mp hx
  rw [mem_box_norm,radius] at hu hl
  push_cast at hu hl
  change 3 ≤ ‖Planar.Recovery.location b x‖ ∧ ‖Planar.Recovery.location b x‖ ≤ 9
  rw [show ‖Planar.Recovery.location b x‖ = b.val * ‖x‖ from norm_sample_site b x]
  have hn := Nat.le_ceil b.val⁻¹
  have hm := Nat.ceil_lt_add_one (inv_nonneg.mpr b.property.le)
  have hi := mul_inv_cancel₀ b.property.ne'
  constructor
  · have hh := mul_le_mul_of_nonneg_left hn b.property.le
    have ht := mul_le_mul_of_nonneg_left (le_of_not_ge hl) b.property.le
    linarith only [hh,ht,hi]
  have hh := mul_lt_mul_of_pos_left hm b.property
  have ht := mul_le_mul_of_nonneg_left hu b.property.le
  linarith only [hh,ht,hi,hb]

theorem noisy_of_both (ha : Tendsto a atTop atBot)
    (h : ∀ d : ℝ, 0 < d → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i : ℕ in atTop,
      ∃ Y : Ramp.Panel, Y.Fits (band (a i)) M ∧
        Screen.Both (ν i) (mass (ν i) (a i)) Y (A i) (B i) d) :
    Noisy ν a A B := by
  intro d hd
  obtain ⟨M,hM,h⟩ := h d hd
  refine ⟨M,hM,?_⟩
  filter_upwards [h,ha.eventually (tendsto_spacing_zero.eventually
    (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num)))] with i hi hb
  obtain ⟨Y,hy,hY⟩ := hi
  exact ⟨Y,(Finset.coe_subset.mpr hy.1).trans (band_inside hb),hy.2,hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel
end
