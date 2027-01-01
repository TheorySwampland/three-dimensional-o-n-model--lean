module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Ranges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The polynomial reserve in the arm geometry pays both rounding errors, including the larger tile used by a parent letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open TreeJet.Elevation (height price)

theorem reserve (h : Layout.Zone m N j p R ρ τ r) :
    320*width m ≤ Layout.diameter ρ τ r := by
  have hj := (Nat.le_mul_of_pos_right 25 (width_pos m)).trans h.large
  have hh : 25 ≤ Survey.thickness 4 (j^N) :=
    hj.trans ((Nat.le_self_pow (by have := h.exponent; omega : N ≠ 0) j).trans
      ((le_max_right 1 _).trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _)))
  rw [mul_comm 320]
  exact (Nat.mul_le_mul_left _ (by omega : 320 ≤ 32*Survey.thickness 4 (j^N))).trans
    h.leg_room.fits

theorem rounding (L D : ℕ) (hq : |q.val⁻¹ / width L - (D:ℝ)| ≤ 2) :
    |q.val⁻¹ - D*(width L:ℝ)| ≤ 2 * width L := by
  have hl : 0 < (width L:ℝ) := Nat.cast_pos.mpr (width_pos L)
  have he := mul_le_mul_of_nonneg_right hq (abs_nonneg (width L:ℝ))
  rw [← abs_mul] at he
  simpa only [abs_of_pos hl,sub_mul,div_mul_cancel₀ _ hl.ne'] using he

theorem short (h : Layout.Zone m N j p R ρ τ r)
    (hw : width l ≤ width m * width L)
    (hs : |q.val⁻¹ / width L - (Layout.height τ r:ℝ)| ≤ 2)
    (hq : |q.val⁻¹ / width l - (D:ℝ)| ≤ 2) :
    16*height L (Layout.diameter ρ τ r) ≤ D*width l := by
  let d := Layout.diameter ρ τ r
  have ht : 2*(d:ℝ) ≤ Layout.height τ r := by
    have hd : (d:ℝ) ≤ ρ.val * Layout.height τ r :=
      Nat.floor_le (mul_nonneg ρ.property.le (Nat.cast_nonneg _))
    have hρ : 2*ρ.val ≤ 1 := by linarith only [h.small,h.sensor]
    linarith only [hd,mul_le_mul_of_nonneg_right hρ
      (Nat.cast_nonneg (α := ℝ) (Layout.height τ r))]
  have ha : width l ≤ d/4*width L :=
    hw.trans (Nat.mul_le_mul_right _ (by have := reserve h; dsimp [d]; omega))
  have hb : width L ≤ d/4*width L := Nat.le_mul_of_pos_left _
    (by have := reserve h; have := width_pos m; dsimp [d]; omega)
  have hl : 2*(width l:ℝ)+2*width L ≤ (d:ℝ)*width L := by
    exact_mod_cast (by
      have hv := Nat.mul_le_mul_right (width L) (Nat.mul_div_le d 4)
      rw [mul_assoc] at hv
      omega : 2*width l+2*width L ≤ d*width L)
  refine (show 16 * height L d ≤ d*width L from
    (Nat.mul_assoc 16 (d/16) (width L)).symm.le.trans
      (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _))).trans ?_
  exact_mod_cast (by
    linarith only [hl,mul_le_mul_of_nonneg_right ht
      (Nat.cast_nonneg (α := ℝ) (width L)),(abs_le.mp (rounding L _ hs)).1,
      (abs_le.mp (rounding l _ hq)).2] : (d:ℝ)*width L ≤ D*(width l:ℝ))

theorem ranges (h : Layout.Zone m N j p R ρ τ r)
    (hr : start m ρ τ ≤ Real.sqrt r.val)
    (hw : width l ≤ width m * width L)
    (hs : |q.val⁻¹ / width L - (Layout.height τ r:ℝ)| ≤ 2)
    (hq : |q.val⁻¹ / width l - (D:ℝ)| ≤ 2) :
    Ranges r q l (height L (Layout.diameter ρ τ r)) D (price ρ+1) := by
  let a := Layout.mark p τ r 0 0
  have hd : 320 ≤ TreeJet.Layout.diameter ρ a :=
    (Nat.le_mul_of_pos_right _ (width_pos m)).trans (reserve h)
  obtain ⟨h₁,h₂⟩ := Restore.size (a := a) h.unit_le hd hs
  exact range_of_offset (wide h hr hw) ((by norm_num : (1:ℝ) ≤ 128).trans h.large_radius)
    h₁ h₂ (short h hw hs hq) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
