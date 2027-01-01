module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Unique

/-! The physical image of the real radial space generates exactly the scalar magnetic sector. No contribution of another sector is required to determine a projected row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode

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

open Stress.Shear.Net
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : space Q →ₗᵢ[ℂ] H} {u v : Uniqueness.Rank.Radial.Wall.Read.space Q Δ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
local notation "T₀" => Disk.toDisk d.scales d.conformal d.plane one_pos

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open Scalar (generated generators Placement)
variable {s} (P : Embedding s d j) {G : Ground H} {U : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode}
local notation "K₀" => generated (generators j c)

omit [CompleteSpace H] in
theorem Embedding.mem (hu : u ∈ core s c) : P.map u ∈ K₀ := by
  let B := ((K₀).restrictScalars ℝ).comap P.map.toLinearMap
  have hK : IsClosed (K₀ : Set H) := isClosed_closure
  have hB : IsClosed (B : Set E) := hK.preimage P.map.continuous
  suffices hb : core s c ≤ B from hb hu
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hB
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  change P.map (output s false ha) ∈ K₀
  rw [P.sample]
  exact Scalar.basic ⟨(Pose.turn d ha).circle d Cayley.pole Cayley.positive,
    congrArg j ((Pose.turn d ha).circle_wave d _ _).symm⟩

theorem Embedding.total (g : Placement G j U d k) {D : Submodule ℂ H}
    (hd : IsClosed (D : Set H))
    (he : ∀ u ∈ core s c, P.map u ∈ D) : K₀ ≤ D := by
  obtain ⟨V,_,_,hv⟩ := g.invert one_pos
  have hx : ∀ x ∈ generators j c, V x ∈ D := by
    refine Scalar.generate (c := c) d.conformal g.angular hd
      V.toContinuousLinearEquiv.toContinuousLinearMap ?_
    intro a ha
    have hh := he _ (single s (Cayley.exterior d ⟨a,ha⟩))
    rw [P.sample,← Port.first,Port.quadrant] at hh
    change V (j a.wave) ∈ D
    rw [hv]
    exact hh
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hd
  rintro _ ⟨a,rfl⟩
  have hh : V (j (Cayley.transform d a).wave) ∈ D := hx _ ⟨_,rfl⟩
  rw [hv] at hh
  change j a.wave ∈ D
  exact (show j (T₀ (Cayley.transform d a).wave) = j a.wave from
    congrArg j (a.circle_twice d Cayley.pole Cayley.positive)) ▸ hh

theorem Embedding.characterize (g : Placement G j U d k) {z y : H}
    (hz : z ∈ K₀) (hy : y ∈ K₀)
    (he : ∀ u ∈ core s c, ⟪z,P.map u⟫_ℂ = ⟪y,P.map u⟫_ℂ) : z = y := by
  let A := innerSL ℂ (z-y)
  have hK : K₀ ≤ A.ker := P.total g A.isClosed_ker fun u hu => by
    change ⟪z-y,P.map u⟫_ℂ = 0
    rw [inner_sub_left,he u hu,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (show ⟪z-y,z-y⟫_ℂ = 0 from hK ((K₀).sub_mem hz hy)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
