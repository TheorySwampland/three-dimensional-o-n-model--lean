module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Peak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Background
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Absorption of an exterior density error for all pairs in one
peak window. The distance factor is independent of the peak, of
the inverse temperature and of the volume of the graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open Critical (slidingConstant sub_mem_double_box)
open Packing (density density_pos)
open NonGaussian (betaChi)

theorem absorb {C : ℝ} (hC : 0 ≤ C) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ β, β ∈ Set.Icc (betaChi/2) betaChi → ∀ i : ℕ, Weak.Peak β i →
      ∀ u ∈ box (3*2^i), ∀ v ∈ box (3*2^i),
        C * (X β (H*2^i) / (↑(H*2^i:ℕ):ℝ)^3) ≤ spinTwoPoint (XY.freeState β) (v-u) := by
  obtain ⟨d,hd,he⟩ := Weak.Peak.enlarged 6
  obtain ⟨H,hH⟩ := exists_nat_gt (max 1 (C * slidingConstant / d))
  have hh : 1 ≤ H := by exact_mod_cast ((le_max_left ..).trans hH.le : (1:ℝ) ≤ H)
  have hc : C * slidingConstant ≤ H * d := (div_le_iff₀ hd).mp ((le_max_right ..).trans hH.le)
  refine ⟨H,hh,fun β hb i hp u hu v hv => ?_⟩
  have hw : v-u ∈ box (6*2^i) := by
    rw [show 6*2^i = 2*(3*2^i) by ring]
    exact sub_mem_double_box hv hu
  refine le_trans ?_ (he ⟨β,hb⟩ i hp _ hw)
  have hl := Ratio.Mark.density_slide (Return.Active.band ⟨β,hb⟩)
    (show 0 < (2:ℕ)^i by positivity) hh
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hh : (0:ℝ) < H)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hl hC).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (density_pos (in_band hb) i).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
