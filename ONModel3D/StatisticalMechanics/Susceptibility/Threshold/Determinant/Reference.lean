module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Input
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! A fixed position and a fixed wall ratio fit in one common local
reference cube, including the fourfold enlargement around the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open Filter Synchronous PhaseDiagram Direction
open Decay.Tensor (point corner norm_corner_le)
open Decay.Chain (site_norm)
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)

theorem Grid.reference_inside {B J R : ℕ} {y : Point}
    (hy : ‖y‖ + 6 ≤ B) (hJ : 1 ≤ J) (hR : 1 ≤ R) :
    move (corner R y) (box (4 * (R / J))) ⊆ box (B*R) := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hi : ‖corner R y‖ ≤ (‖y‖ + 2) * R := by
    refine site_norm hR ((norm_le_norm_sub_add _ y).trans ?_)
    have h : 2 / (R:ℝ) ≤ 2 := div_le_self zero_le_two hr
    linarith only [h, norm_corner_le hR y]
  have hle : R / J ≤ R := (Nat.div_le_div_left hJ Nat.one_pos).trans_eq (Nat.div_one _)
  intro t ht
  have hu : t - corner R y ∈ box (4 * (R / J)) :=
    (mem_move (corner R y) _).mp (by simpa using ht)
  have hv : ‖t - corner R y‖ ≤ 4 * (R:ℝ) :=
    (mem_box_norm.mp hu).trans (by exact_mod_cast Nat.mul_le_mul_left 4 hle)
  rw [mem_box_norm, Nat.cast_mul]
  linarith only [norm_le_norm_sub_add t (corner R y), hi, hv,
    mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg R : (0:ℝ) ≤ R)]

theorem Grid.radius_grows {R : ℕ → ℕ} {J : ℕ} (hr : Tendsto R atTop atTop) (hJ : 1 ≤ J) :
    Tendsto (fun i => R i / J) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  exact (hr.eventually_ge_atTop (n*J)).mono fun _ hi => (Nat.le_div_iff_mul_le hJ).mpr hi

variable {F : ℕ → Frame} {R d : ℕ → ℕ} {X : ℕ → Reading}

theorem Shifted.small (h : Shifted F R d X) (hr : Tendsto R atTop atTop)
    {J : ℕ} (hJ : 1 ≤ J) : ∀ᶠ i in atTop, d i ≤ R i / J := by
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  filter_upwards [h.sizes.eventually_le_const (one_div_pos.mpr hj), hr.eventually_ge_atTop 1]
    with i hi hR
  have hu := (div_le_div_iff₀ (Nat.cast_pos.mpr hR : 0 < (R i:ℝ)) hj).mp hi
  rw [one_mul] at hu
  exact (Nat.le_div_iff_mul_le hJ).mpr (by exact_mod_cast hu)

theorem Shifted.localize (h : Shifted F R d X) (hr : Tendsto R atTop atTop)
    {J : ℕ} (hJ : 1 ≤ J) :
    ∀ᶠ i in atTop, DependsOn (X i) (box (R i/J) : Set Site) := by
  filter_upwards [h.support, h.small hr hJ] with i hi hd
  exact hi.mono (Finset.coe_subset.mpr (QuantumFieldTheory.SpinField.Critical.Cut.box_subset hd))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end
