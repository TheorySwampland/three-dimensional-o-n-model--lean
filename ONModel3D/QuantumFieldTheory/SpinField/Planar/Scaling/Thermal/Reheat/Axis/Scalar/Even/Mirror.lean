module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointGram
public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.Euclidean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! Reflection preserves the internal radius of a pair and
separates its two halves by their positive time coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)

def twin (Y : Config 2 2) : Config 2 2 :=
  fun i => (coordinateFieldMirror 0).reflect (Y i)

theorem twin_injective {Y : Config 2 2} (hY : Rotation.Positive 0 Y) :
    Function.Injective (Fin.append (twin Y) Y) :=
  Rotation.chart_injective (hY.pair hY)

private theorem reflect_radius (x : Point 2) : radius ((coordinateFieldMirror 0).reflect x) = radius x := by
  unfold radius
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordinateFieldMirror_reflect_apply]
  split <;> simp

theorem twin_within {Y : Config 2 2} {r : ℝ} (hsep : radius (Y 1-Y 0) = r)
    (i j : Fin 2) (hij : i ≠ j) :
    radius (Y i-Y j) = r ∧ radius (twin Y i-twin Y j) = r := by
  have hs : radius (Y 0-Y 1) = r := by
    rw [← neg_sub (Y 1) (Y 0), Stress.Geometry.radius_neg, hsep]
  have hd : radius (Y i-Y j) = r := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hs
    · exact hsep
    · exact (hij rfl).elim
  refine ⟨hd, ?_⟩
  change radius ((coordinateFieldMirror 0).reflect (Y i) -
    (coordinateFieldMirror 0).reflect (Y j)) = r
  rwa [← map_sub, reflect_radius]

theorem twin_cross {Y : Config 2 2} {R : ℝ} (hy : ∀ k, R/16 < Y k 0) (i j : Fin 2) :
    R/8 < radius (Y i-twin Y j) := by
  have hcoord : (Y i-twin Y j) 0 = Y i 0 + Y j 0 := by
    simp only [Pi.sub_apply, twin, coordinateFieldMirror_reflect_apply, ite_true, sub_neg_eq_add]
  have hpos : R/8 < (Y i-twin Y j) 0 := by
    rw [hcoord]
    linarith only [hy i,hy j]
  have hnorm : ‖(Y i-twin Y j) 0‖ ≤ ‖Y i-twin Y j‖ := norm_le_pi_norm _ _
  rw [Real.norm_eq_abs] at hnorm
  exact hpos.trans_le ((le_abs_self _).trans (hnorm.trans (Collision.norm_le_radius _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
end
