module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Diameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common update radius for the fine and parent axial reference pairs. Their distances need not arise from a survey record. -/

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

def axisRadius (D w : ℕ) := (D/32)*w

theorem axis_bounds (hD : 409600 ≤ D) (w : ℕ) :
    16*axisRadius D w ≤ D*w ∧
    (D+1)*w ≤ 64*axisRadius D w ∧
    √(D:ℝ)*(10*w) ≤ axisRadius D w := by
  have hu : D+1 ≤ 64*(D/32) := by omega
  have hh : 640 ≤ √(D:ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hD)
  have hv := (mul_le_mul_of_nonneg_right hh (sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))
  have hu' : (D:ℝ)+1 ≤ 64*↑(D/32:ℕ) := by exact_mod_cast hu
  have he : √(D:ℝ)*10 ≤ ↑(D/32:ℕ) := by linarith only [hu',hv]
  unfold axisRadius
  rw [← mul_assoc,← mul_assoc 64,← mul_assoc (√(D:ℝ)),Nat.cast_mul]
  exact ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ hu,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)⟩

theorem axial_range {E w : ℕ} (hD : 409600 ≤ D) (hr : r.val = D)
    (hw : width l ≤ w) (hd : D*w ≤ E*width l)
    (hu : D*w ≤ meshRadius q) (hm : meshRadius q ≤ (D+1)*w)
    (hq : |q.val⁻¹ / width l - (E:ℝ)| ≤ 1) :
    Ranges r q l (axisRadius D w) E 65 := by
  obtain ⟨hl,h₁,h₂⟩ := axis_bounds hD w
  have hv : √r.val*(10*width l) ≤ axisRadius D w := by
    rw [hr]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) (by norm_num : (0:ℝ) ≤ 10))
        (sqrt_nonneg _)).trans h₂
  rw [show (65:ℝ) = 64+1 by norm_num]
  exact range_of_offset hv (by rw [hr]; exact_mod_cast (show 1 ≤ D by omega))
    ((by omega : axisRadius D w ≤ D*w).trans hu) (by exact_mod_cast hm.trans h₁)
    (hl.trans hd) (hq.trans (by norm_num))

theorem reciprocal_range (hD : 409600 ≤ D) (hr : r.val = D) (l : ℕ) :
    ∃ q : Spacing, Ranges r q l (axisRadius D (width l)) D 65 := by
  have hp : 0 < D := by omega
  have hn := Nat.mul_pos hp (width_pos l)
  let q : Spacing := ⟨(((D * width l:ℕ):ℝ))⁻¹,inv_pos.mpr (Nat.cast_pos.mpr hn)⟩
  have he : q.val⁻¹ = ((D*width l:ℕ):ℝ) := inv_inv _
  have hm : meshRadius q = D*width l := by
    change max 1 ⌊q.val⁻¹⌋₊ = _
    rw [he,Nat.floor_natCast,max_eq_right hn]
  refine ⟨q,axial_range hD hr le_rfl le_rfl hm.ge
    (hm.le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) ?_⟩
  rw [he,Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (width_pos _)).ne',
    sub_self,abs_zero]
  exact zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
