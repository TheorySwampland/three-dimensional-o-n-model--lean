module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Scaled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rescale a bounded reading from its wall to the terminal unit
ball. Its state is unchanged when measured at the new radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw normalizedKernel axialUnit)
open Selection.Network.Height
open Selection.Network.Height.Window (readings synth_basis)
open Selection.Network.Eliminate (low sampleMesh sampleMesh_val)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber)
open Selection.Letter.Packet.Field.Annulus.Symmetry (average average_apply)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Shear.Positive (vacuum)
open Recursion.Hop (evenColumn evenColumn_apply)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ p : ℝ} {S : LatticeFamily} {R c : Spacing}
    {i : ℕ → ℕ} {I : Type} [Fintype I] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (s : Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (e : OrthonormalBasis I ℝ (low Q Δ p)) (F : I → readings (chamber 0 c))

local notation "v₀" => vacuum (normalizedKernel Q) Δ

open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Thermal.Bond.Single (field field_mul reciprocalScale)
open Annulus (Local move move_zero)
open Recovery.Strong.Magnetic (info)
open Recursion.Hop (spot cell spot_cell)

def resizeTo (R r : Spacing) : Spacing := Dilation.mesh (reciprocalScale R) r

theorem resizeTo_val (R r : Spacing) : (resizeTo R r).val = R.val⁻¹ * r.val := rfl

theorem projected (hc : c.val ≤ R.val) (X : readings (chamber 0 c)) (r : Spacing) :
    Local r (X.val ∘ affine Δ 0 (resizeTo R r)) := by
  obtain ⟨B,hB⟩ := X.property.2.1
  refine ⟨X.property.1.comp (affine_info Δ 0 (resizeTo R r) ?_),B,fun _ => hB _⟩
  intro y hy
  change Critical.Interaction.radius ((resizeTo R r).val⁻¹ • (y - 0) - 0) < c.val at hy
  have hw := hy.trans_le hc
  rw [sub_zero,sub_zero,Geometry.interaction_radius,Geometry.radius_smul
    (inv_pos.mpr (resizeTo R r).property).le,← div_eq_inv_mul,div_lt_iff₀ (resizeTo R r).property,
    resizeTo_val,mul_inv_cancel_left₀ R.property.ne',← Geometry.interaction_radius] at hw
  exact hw

private theorem resizeTo_field (R r : Spacing) (ω : Field 2) :
    affine Δ 0 (resizeTo R unit) (affine Δ 0 r ω) = affine Δ 0 (resizeTo R r) ω := by
  have he : Dilation.mesh (resizeTo R unit) r = resizeTo R r := by
    refine Subtype.ext ?_
    change (R.val⁻¹ * 1)*r.val = R.val⁻¹ * r.val
    rw [mul_one]
  simp only [affine,Function.comp_apply,move_zero,← field_mul,he]

private theorem resizeTo_same (R : Spacing) (ω : Field 2) : affine Δ 0 (resizeTo R R) ω = ω := by
  have he : resizeTo R R = unit := Subtype.ext (inv_mul_cancel₀ R.property.ne')
  rw [affine,he,Function.comp_apply,move_zero]
  apply ContinuousLinearMap.ext
  intro f
  change (1:ℝ)^(Δ-3) * ω (Dilation.pull (reciprocalScale unit) f) = ω f
  rw [Real.one_rpow,one_mul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  change f ((1:ℝ)⁻¹ • x) = _
  rw [inv_one,one_smul]

private theorem projected_unit (hc : c.val ≤ R.val) (X : readings (chamber 0 c)) (r : Spacing) :
    (projected (Δ := Δ) hc X r).read s = (projected (Δ := Δ) hc X unit).read s := by
  let Y := (projected (Δ := Δ) hc X unit).vector s
  rw [Annulus.Local.read,Annulus.Local.read,← inward_place s 0 r Y]
  refine congrArg _ (Subtype.ext ?_)
  change ((projected (Δ := Δ) hc X r).vector s).val = place s 0 r Y.val
  apply Lp.ext
  have hh := preserving s 0 r
  refine ((projected (Δ := Δ) hc X r).represents s).trans (EventuallyEq.symm ?_)
  refine (Lp.coeFn_compMeasurePreserving _ hh).trans ?_
  refine (hh.quasiMeasurePreserving.ae_eq_comp ((projected (Δ := Δ) hc X unit).represents s)).trans ?_
  exact .of_forall fun ω => congrArg X.val (resizeTo_field (Δ := Δ) R r ω)

theorem projected_read (hc : c.val ≤ R.val) (X : readings (chamber 0 c)) (r : Spacing) :
    (projected (Δ := Δ) hc X r).read s = wall s hc X := by
  rw [projected_unit s hc X r,← projected_unit s hc X R,wall_apply]
  have he : X.val ∘ affine Δ 0 (resizeTo R R) = X.val := funext fun ω => congrArg X.val (resizeTo_same (Δ := Δ) R ω)
  have hv : (projected (Δ := Δ) hc X R).vector s = (wallLocal hc X).vector s := by
    refine Subtype.ext (Lp.ext ?_)
    refine ((projected (Δ := Δ) hc X R).represents s).trans ?_
    rw [he]
    exact ((wallLocal hc X).represents s).symm
  rw [Annulus.Local.read,hv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
