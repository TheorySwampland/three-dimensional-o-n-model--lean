module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Reading

/-! To verify the exterior observation it suffices to identify its normalized magnetic projection with the integrated column of a unit disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Scalar (Test)
open Pose (near)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ T R r t : ℝ} {w : ℂ} {a : Test Q c} {d : Scalar.Law Q c Δ}
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Channel (output record)
open Cayley (Far)
open Stress.Insertion.Radial (flow flow_symm UnitRadius)
open Plane.Vertex (Joint chart chart_outer chart_inside chart_inward)
variable (s : Radial.System Q Δ) (h : Joint Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "fₜ" => flow (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ

variable {D : ℝ} {W : Test Q c → ℂ} {u : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}

theorem nested (d : Scalar.Law Q c Δ) (w : ℂ) (hD : 0 < D) (hR : 0 < R) (a : Test Q c) :
    near d 0 hR (near d w hD a) = near d w (mul_pos hD hR) a := by
  have he (b : Test Q c) : b.offset d.conformal 0 = b := by
    refine Test.ext (SchwartzMap.ext fun x => ?_)
    change Relocate.shift 0 b.f x = b.f x
    rw [Relocate.shift_apply,Cayley.origin,add_zero]
  rw [near,he,near,Cayley.resize_twice d]
  rfl

theorem outside_read (d : Scalar.Law Q c Δ) (hD : 0 < D) (hR : 0 < R)
    (hu : Mode.Reads s d W w (mul_pos hD hR) u)
    (A : Ward.Component Q Δ) {l : Spacing} (hl : l.val + 1 ≤ R)
    (hv : ∀ v ∈ Mode.core s c, ⟪u,v⟫_ℝ = ⟪column A 0 1 l ⟨R,hR⟩,v⟫_ℝ)
    (ha : Trial.Away w (D*R) a) :
    (W a).re = A.response 0 1 c (near d w hD a).f (near d w hD a).support := by
  have he := (far d w (mul_pos hD hR)).mpr ha
  have hb : Far (near d 0 hR (near d w hD a)) := by rw [nested]; exact he
  rw [hu.observe _ he,hv _ (Mode.single s he)]
  have hy := Mode.identify s false he hb (nested d w hD hR a).symm
  rw [hy]
  exact coefficient A d false hb hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
