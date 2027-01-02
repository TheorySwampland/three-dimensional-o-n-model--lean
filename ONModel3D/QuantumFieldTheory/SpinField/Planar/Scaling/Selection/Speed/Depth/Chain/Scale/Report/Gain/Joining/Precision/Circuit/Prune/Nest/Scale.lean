module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Tame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport scales and distances when a sphere is put into unit coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Network.Diagram (radius_triangle radius_distance_comm)
open Stress.Geometry (radius_smul radius_pos)
open Critical (Spacing)
open scoped Classical

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

variable {x y z u v : Point 2} {r R t : ℝ} {f : Point 2 → Point 2} {k : Point 2 → ℝ}

def recenter (c : Point 2) (s : Spacing) (f : Point 2 → Point 2) :=
  fun y => s.val⁻¹ • (f y-c)

def stretch (s : Spacing) (k : Point 2 → ℝ) :=
  fun y => Real.sqrt s.val⁻¹ * k y

theorem stretch_sq (s : Spacing) (k : Point 2 → ℝ) (y : Point 2) :
    (stretch s k y)^2 = s.val⁻¹ * k y ^ 2 := by
  rw [stretch,mul_pow,Real.sq_sqrt (inv_pos.mpr s.property).le]

theorem Tame.recenter (h : Tame x r f k) (c : Point 2) (s : Spacing) :
    Tame x r (Nest.recenter c s f) (stretch s k) := by
  have ht := Real.sqrt_pos_of_pos (inv_pos.mpr s.property)
  refine ⟨h.radius,fun _ hy => mul_pos ht (h.positive _ hy),?_,?_⟩
  · intro u hu v hv
    rw [Nest.recenter,Nest.recenter,← smul_sub,sub_sub_sub_cancel_right,
      radius_smul (inv_pos.mpr s.property).le,h.metric _ hu _ hv,stretch,stretch]
    calc
      _ = (Real.sqrt s.val⁻¹)^2 * (k u * k v * ρ (u-v)) := by
        rw [Real.sq_sqrt (inv_pos.mpr s.property).le]
      _ = _ := by ring
  intro u hu v hv
  exact (mul_le_mul_of_nonneg_left (h.slope _ hu _ hv) ht.le).trans_eq (by
    simp only [stretch,mul_add,mul_assoc])

theorem Tame.image_distance (h : Tame x r f k) (hu : u ∈ patch x r) (hv : v ∈ patch x r) :
    ρ (f u-f v) ≤ 2 * k v ^ 2 * ρ (u-v) := by
  rw [h.metric u hu v hv,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.compare hu hv) (h.positive _ hv).le) (radius_nn _)

theorem Tame.scale_distance (h : Tame x r f k) (hu : u ∈ patch x r) (hv : v ∈ patch x r) :
    k v ^ 2 * ρ (u-v) ≤ 2 * ρ (f u-f v) := by
  rw [h.metric u hu v hv,sq,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.compare hv hu) (h.positive _ hv).le) (radius_nn _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
