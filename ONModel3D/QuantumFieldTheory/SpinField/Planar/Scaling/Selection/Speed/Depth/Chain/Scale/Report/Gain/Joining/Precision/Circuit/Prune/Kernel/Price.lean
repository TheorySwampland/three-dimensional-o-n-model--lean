module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Template
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Fix the observation radius from the two finite supports of the common book. The enlargement needed in the earlier volume quote is known at this point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Network.Flow
open Network.Flow.Mark (Book)
open Depth.Radial.Magnetic.Word

variable {κ : Type} [Fintype κ] (b : Book κ)

def clearance := (Geometry.margin b.inner b.outer).choose

theorem clearance_spec : Geometry.Margin (clearance b) b.inner b.outer :=
  (Geometry.margin b.inner b.outer).choose_spec

def aperture := clearance b / (128 * (1+b.unit.val))

def probeSize := max 32 (max (8/aperture b) (8/(aperture b*b.unit.val)))

theorem aperture_pos : 0 < aperture b :=
  div_pos (clearance_spec b).positive (mul_pos (by norm_num) (add_pos one_pos b.unit.property))

theorem aperture_eq : aperture b * (128 * (1+b.unit.val)) = clearance b :=
  div_mul_cancel₀ _ (mul_pos (by norm_num) (add_pos one_pos b.unit.property)).ne'

theorem aperture_bounds :
    16*aperture b ≤ clearance b ∧ 16*(aperture b*b.unit.val) ≤ clearance b := by
  have hv := mul_pos (aperture_pos b) b.unit.property
  constructor <;> linarith only [aperture_eq b,aperture_pos b,hv]

theorem aperture_small : aperture b ≤ 1 :=
  by linarith only [(aperture_bounds b).1,(clearance_spec b).small]

theorem probeSize_large : 32 ≤ probeSize b := le_max_left _ _

theorem probeSize_ordinary : 8 ≤ probeSize b * aperture b :=
  (div_le_iff₀ (aperture_pos b)).mp ((le_max_left _ _).trans (le_max_right _ _))

theorem probeSize_template : 8 ≤ probeSize b * (aperture b*b.unit.val) :=
  (div_le_iff₀ (mul_pos (aperture_pos b) b.unit.property)).mp
    ((le_max_right _ _).trans (le_max_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
