module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Symmetry.Negative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Spin

/-! The parity of a disjoint union factors through its inventory independently of the representative used to realize it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Symmetry

open Network Network.Flow Finset
open Letter.Period.Magnetic (N)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project reprice)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F}

set_option maxHeartbeats 540000

open Mark (negative)
open Mark.Orbit (polarity)
open Spherical.Projection.Polarity (neg)

open Pressure.Convolution (Space kernel combine project_product)
open Spherical.Projection.Polarity (neg_raw)
open Spherical.Projection.Registration (vacuum)

theorem polarity_join {g f z : Graph} (he : inventory z = inventory g + inventory f) :
    polarity negative z.word = polarity negative g.word * polarity negative f.word := by
  rw [← Convolution.inventory_union] at he
  rw [polarity_eq he,Spherical.Projection.Registration.Patch.union,
    Spherical.Projection.Polarity.pool_sign,Fintype.prod_bool]
  exact mul_comm _ _

theorem polarity_square (g : Graph) :
    polarity negative g.word * polarity negative g.word = 1 := by
  rw [← sq,← sq_abs,Mark.Orbit.abs_polarity,one_pow]

theorem sign_twice (M : Model F) (r : ℝ) (x : Space M r) : sign M r (sign M r x) = x := by
  obtain ⟨x,rfl⟩ := Convolution.surjective M r x
  rw [sign_project,sign_project,Spherical.Projection.Coupling.neg_twice]

theorem sign_raw (M : Model F) (r : ℝ) (g : Graph) :
    sign M r (project M r (M.raw r g)) = polarity negative g.word • project M r (M.raw r g) := by
  rw [sign_project,neg_raw,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Symmetry
end
