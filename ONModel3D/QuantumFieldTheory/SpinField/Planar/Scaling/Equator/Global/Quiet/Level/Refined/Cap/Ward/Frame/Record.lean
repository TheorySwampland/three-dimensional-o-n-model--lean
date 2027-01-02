module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Mode

/-! The Euclidean affine identity determines the entire observation
and thus its exterior modal readout. The displacement can have a
time component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
open QFTInfra.Foundation (radius)
open Cayley (Far)
variable {l : Spacing}

open MeasureTheory
open Selection.Letter.Packet.Field
open Plane.Vertex (affine place preserving)
open Channel (record shape compact output)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Thermal.Bond.Single (reciprocalScale)
variable (s : Radial.System Q Δ) (j : Plane.Vertex.Joint Q)

theorem point_value (h : Local Δ u l.val f g) (ω : Field 2) :
    Level.value (c / gain Q) g.f (affine Δ u l ω) = Level.value (c / gain Q) f.f ω := by
  change (c/gain Q) * (l.val ^ (Δ-3) * ω (SchwartzMap.compSubConstCLM ℝ u
    (Dilation.pull (reciprocalScale l) (componentTest (N := 2) 0 g.f)))) =
      (c/gain Q) * ω (componentTest 0 f.f)
  rw [← smul_eq_mul (l.val^(Δ-3)),← map_smul]
  refine congrArg (fun t => c/gain Q * ω t) (SchwartzMap.ext fun y => ?_)
  change l.val^(Δ-3) • (g.f (l.val⁻¹ • (y-u)) • EuclideanSpace.single (0 : Fin 2) (1:ℝ)) =
    f.f y • EuclideanSpace.single 0 (1:ℝ)
  rw [h,smul_inv_smul₀ l.property.ne',sub_add_cancel,smul_smul,
    ← neg_sub Δ 3,rpow_neg l.property.le,mul_inv_cancel_left₀ (rpow_pos_of_pos l.property _).ne']

theorem placed (h : Local Δ u l.val f g) :
    Plane.Vertex.place s u l (record s false g) = record s false f := by
  have hp := preserving s u l
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hp).trans ?_
  refine (hp.quasiMeasurePreserving.ae_eq_comp (Ward.packet_ae s c _ (compact false g))).trans ?_
  refine EventuallyEq.trans (.of_forall fun ω => ?_) (Ward.packet_ae s c _ (compact false f)).symm
  exact congrArg exp (point_value h ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
