module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Leg

/-! The printed coefficients are fixed at the base exponent. Their legs are substituted in the actual unit of the marked sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open scoped Classical

structure Book (κ : Type) where
  lo : ℝ
  hi : ℝ
  small : hi ≤ 1/4
  base : ℝ
  unit : Spacing
  left : κ → Eliminate.Label lo hi →₀ ℝ
  right : κ → Mobius.Table.Outside →₀ ℝ

namespace Book

variable {κ : Type} (b : Book κ)

def inner := Cut.unitCoeff b.unit b.base b.left
def outer := Cut.unitCoeff b.unit b.base b.right

def ends [Fintype κ] := Ends.code b.left b.right b.base b.unit

def scheme (s : Diagram.Shape) := Cut.scheme b.base b.inner b.outer s

variable (J : Type) [CommRing J] [Algebra ℝ J]

def front (q : Sphere) (k : κ) : Space J :=
  ∑ w : (b.inner k).support, algebraMap ℝ J (b.inner k w.val) •
    word J ((Pattern.direct w.val).at b.unit q)

def rear (q : Sphere) (k : κ) : Space J :=
  ∑ w : (b.outer k).support, algebraMap ℝ J (b.outer k w.val * (w.val.val.scale b.base)⁻¹) •
    word J ((Pattern.inverted w.val).at b.unit q)

theorem reflect (w : Mobius.Table.Outside) (Δ : ℝ) :
    Pattern.reflectFactor w Δ = (w.val.scale Δ)⁻¹ := by
  rw [Pattern.reflectFactor,Stress.Insertion.Radial.Word.scale,← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := Stress.Geometry.radius_pos (w.val.nonzero i)
  change ((1:ℝ)^2 / QFTInfra.Foundation.radius (w.val.point i - 0)^2)^Δ = _
  rw [sub_zero,one_pow,one_div,Real.inv_rpow (sq_nonneg _),
    Real.rpow_mul hp.le,Real.rpow_two]

theorem right_unit (k : κ) (w : Mobius.Table.Outside) :
    b.outer k w * (w.val.scale b.base)⁻¹ = b.right k w *
      (Pattern.reflectFactor w b.base * (Pattern.inverted w).stripUnit b.base b.unit) := by
  rw [outer,Cut.unitCoeff_apply,reflect,mul_assoc,mul_comm _ ((w.val.scale b.base)⁻¹)]
  rfl

end Book

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
