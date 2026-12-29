module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Average.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Iteration.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Parity

/-! Reflect the normal coordinate across the plane halfway between
layers zero and one. Transverse coordinates and internal labels are
preserved, and the finite-box decomposition transforms layerwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Reference Meet.Reading Filter
open Critical
open Recovery.Letter.Restart.Symmetry (Group3)
open LocalTest (regular)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Meet.Restart.Layer (shiftMap shiftMap_add)

def reflect : Group3 := (⟨1,fun i => decide (i = 0)⟩,1)

theorem reflect_site (j : ℤ) (y : Tangent) :
    Recovery.Letter.Restart.Symmetry.site reflect.1 (site j y) = site (-j) y := by
  funext i
  change (if decide (i = 0) then -(site j y i) else site j y i) = site (-j) y i
  cases i using Fin.cases <;> simp

def theta : Module.End ℝ (regular v.fixed) :=
  (shiftMap v.fixed v.homogeneous (site 1 0)).comp (v.U.onTest v.fixed reflect)

private theorem theta_move (x : regular v.fixed) (j : ℤ) (y : Tangent) :
    theta v (shiftMap v.fixed v.homogeneous (site j y) x) =
      shiftMap v.fixed v.homogeneous (site (1-j) y) (v.U.onTest v.fixed reflect x) := by
  rw [theta,LinearMap.comp_apply,v.U.onTest_shift,v.sites,reflect_site,
    ← LinearMap.comp_apply,← shiftMap_add,← site_add,zero_add,sub_eq_add_neg]

theorem theta_shift {x : regular v.fixed} (hx : x ∈ v.U.Sym v.fixed) (j : ℤ) (y : Tangent) :
    theta v (shiftMap v.fixed v.homogeneous (site j y) x) =
      shiftMap v.fixed v.homogeneous (site (1-j) y) x := by
  rw [theta_move,hx.2 reflect]

theorem theta_piece {x : regular v.fixed} (hx : x ∈ v.U.Sym v.fixed)
    (n : ℕ) (j : ℤ) (y : Tangent) :
    theta v (shiftMap v.fixed v.homogeneous (site j y) (piece x n)) =
      shiftMap v.fixed v.homogeneous (site (1-j) y) (piece x n) := by
  have he : piece (v.U.onTest v.fixed reflect x) n = v.U.onTest v.fixed reflect (piece x n) :=
    Subtype.ext (v.U.operator_slice v.fixed reflect n x.val)
  rw [theta_move,← he,hx.2 reflect]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
