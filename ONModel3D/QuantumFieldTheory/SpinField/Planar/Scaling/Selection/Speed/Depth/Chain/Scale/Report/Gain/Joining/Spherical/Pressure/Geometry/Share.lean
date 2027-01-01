module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Route
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The allowed charge of one connected input after removing the constant per atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas Translation.Vacuum
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {hb : 0 < b}
    {u : Finset (Object (Cell (n*b)))} {i : Finset (Cell (n*b))}

variable {C D R : ℝ} {k : ℕ}

def share {X : Type} (C D : ℝ) (t : Finset (Object X)) :=
  exp ((C+2)*total t-t.card*D)

def multiplier (D R : ℝ) := 2 * R * exp D

theorem exact_share {X : Type} (C D R : ℝ) (t : Finset (Object X)) :
    2^t.card * (∏ i ∈ t, R * exp ((C+2)*(Fusion.degree Finset.card i:ℝ))) =
    share C D t * multiplier D R ^ t.card := by
  rw [prod_mul_distrib,prod_const,← Real.exp_sum,← mul_sum,← Nat.cast_sum,
    share,multiplier,mul_pow,mul_pow,← Real.exp_natCast_mul,Real.exp_sub]
  unfold total
  have he := (Real.exp_pos ((t.card:ℝ)*D)).ne'
  field_simp

theorem per_atom (hu : u ∈ source n b A ha) {j : Object (Cell (n*b))} (hj : j ∈ u) :
    (regionOf j).card ≤ Fusion.degree Finset.card j :=
  Fusion.region_size (G := blocks (contact (n*b) A ha)) (S := active (n*b) A ha)
    (U := id) (fun _ _ => le_rfl) j (mem_powerset.mp (mem_filter.mp hu).1 hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
