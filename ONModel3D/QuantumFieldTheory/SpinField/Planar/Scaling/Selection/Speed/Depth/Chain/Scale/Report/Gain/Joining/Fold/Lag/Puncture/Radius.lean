module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All positions use the same translated origin. Keep the physical short unit when bounding the marked and the two reference centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Network Real
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready scene)
open Contact (Words)
open Survey (Index)

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    {t : F.Tone} {j : ℕ} {w : Words t}

theorem radius (hτ : b.unit.val ≤ 1) (hw : Ready ε t j w)
    (i : Index (Contact.marks b t j w)) :
    let a := (Contact.marks b t j w).get i
    ‖a.1‖ ≤ (2+9*F.period)*F.period^j ∧ (a.2.1:ℝ) ≤ F.period*F.period^j := by
  let v := Target.atom w i
  have hv := hw.safe.allowed _ (Target.atom_mem i)
  have hq := pow_pos F.period_pos j
  have hl := one_le_pow₀ F.period_gt.le (n := j)
  have h₁ := Signal.bound (Signal.step F j) (Signal.place_le t v hv)
  have h₂ := (Short.comparison b.unit hτ F.ratio.property (scene t) v).2.trans
    (hw.units _ (Target.atom_mem i)).2
  have hp := (Short.comparison b.unit hτ F.ratio.property (scene t) v).1
  have hu := mul_pos (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) v) b.unit.property
  rw [Target.at_index hw i]
  constructor
  · refine (mem_box_norm.mp h₁).trans ?_
    have h₀ : 0 ≤ ((F.period^j)⁻¹ + 9*F.period)/(F.period^j)⁻¹ := by
      have := F.period_pos
      positivity
    refine (Nat.ceil_lt_add_one h₀).le.trans ?_
    rw [div_inv_eq_mul,add_mul,inv_mul_cancel₀ hq.ne']
    linarith only [hl]
  refine (Nat.floor_le (div_nonneg (hu.le.trans hp) (Signal.step F j).property.le)).trans ?_
  change Short.size b.unit F.ratio.val (scene t) v / (F.period^j)⁻¹ ≤ _
  rw [div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right h₂ hq.le

theorem unit_lower (hτ : b.unit.val ≤ 1) (hw : Ready ε t j w)
    (i : Index (Contact.marks b t j w)) (hi : 0 < ((Contact.marks b t j w).get i).2.1) :
    exp (-(Tree.scope F * F.size t)) * b.unit.val * F.period^j ≤
      2 * (((Contact.marks b t j w).get i).2.1:ℝ) := by
  let v := Target.atom w i
  have hu := (Magnetic.Word.Geometry.limits t v (hw.safe.allowed _ (Target.atom_mem i))).1
  have hq := (mul_le_mul_of_nonneg_right hu b.unit.property.le).trans
    (Short.comparison b.unit hτ F.ratio.property (scene t) v).1
  have h₁ : (1:ℝ) ≤ ((Contact.marks b t j w).get i).2.1 := Nat.one_le_cast.mpr hi
  refine (mul_le_mul_of_nonneg_right hq (pow_pos F.period_pos j).le).trans ?_
  have h₂ : Short.size b.unit F.ratio.val (scene t) v * F.period^j <
      (((Contact.marks b t j w).get i).2.1:ℝ) + 1 := by
    rw [Target.at_index hw i]
    change _ < (⌊Short.size b.unit F.ratio.val (scene t) v / (F.period^j)⁻¹⌋₊:ℝ) + 1
    rw [div_inv_eq_mul]
    exact Nat.lt_floor_add_one _
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
