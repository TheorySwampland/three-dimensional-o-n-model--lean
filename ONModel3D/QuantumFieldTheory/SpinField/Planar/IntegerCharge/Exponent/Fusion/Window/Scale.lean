module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Motion

/-! The four independent tests acquire four magnetic weights when
their widths are scaled together. Their lattice moments converge at
every fixed width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Critical Scaling Scaling.Collision Filter
open Estimate (green)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

theorem scale (h : Quad.Data ν S z μ Δ α) (Y Z : Tests) (s : Spacing) :
    fourPoint μ (shrink Y s) (shrink Z s) = ↑((green Δ s.val)^2) * fourPoint μ Y Z := by
  let r : Spacing := ⟨s.val⁻¹, inv_pos.mpr s.property⟩
  have he (T : Tests) (i : Fin 2) : shrink T s i = Radial.density r (T i) := by
    ext y
    rw [shrink, localize_apply, sub_zero, ← inv_pow]
    rfl
  have hp : (r.val ^ Δ) ^ (2+2 : ℕ) = (green Δ s.val)^2 := by
    rw [green, neg_mul, Real.rpow_neg s.property.le, ← Real.inv_rpow s.property.le,
      two_mul Δ, Real.rpow_add (inv_pos.mpr s.property), mul_pow, pow_add]
  simpa only [fourPoint_eq, he, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    ← Complex.ofReal_pow, hp] using h.moment_density r [Z 0,Z 1] [Y 0,Y 1]

theorem tendsto_four (h : Quad.Data ν S z μ Δ α) (Y Z : Tests) :
    Tendsto (fun k => (fourPoint (law ν S z (Sample.step k)) Y Z).re) atTop
      (𝓝 (fourPoint μ Y Z).re) := by
  simp only [fourPoint_eq]
  exact (Complex.continuous_re.tendsto _).comp ((tendsto_moment h.limit _ _).comp step_limit)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
