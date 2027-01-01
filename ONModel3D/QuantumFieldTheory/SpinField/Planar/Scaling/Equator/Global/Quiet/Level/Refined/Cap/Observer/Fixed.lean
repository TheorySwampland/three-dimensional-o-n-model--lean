module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Closure

/-! Projection of the self-adjoint physical reading to the magnetic sector commutes with the disk polar conjugation. The projected row is therefore itself a limit of bounded self-adjoint quarter vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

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
variable {s} {P : Mode.Embedding s d j} {G : Ground H} {U : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode}
local notation "K₀" => generated (generators j c)

local notation "C₀" => Mode.core s c
variable {x y z : H} {W : Test Q c → ℂ} {hr : 0 < r} {hR : 0 < R}

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular (Cyclic polar standard polar_twice conjugation_inner)
open UniqueCFT.Geometry.Wedge (conjugate)
local notation "B" => planeNet G.net (ball 0 1)
variable (f : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (f' : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (g : Placement G j U d k) (hc : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
local notation "J₁" => polar (standard f f')


include hk in
theorem project_fixed [(generated (generators j c)).HasOrthogonalProjection]
    (hz : J₁ z = z) : J₁ ((K₀).starProjection z) = (K₀).starProjection z := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Mark.invariant (hk f f') ((K₀).starProjection_apply_mem z)) fun y hy => ?_
  have he : z - J₁ ((K₀).starProjection z) = J₁ (z - (K₀).starProjection z) := by
    rw [map_sub,hz]
  have hf : ⟪J₁ (z - (K₀).starProjection z),J₁ (J₁ y)⟫_ℂ = ⟪J₁ y,z - (K₀).starProjection z⟫_ℂ := conjugation_inner _ _ _
  rw [he,← polar_twice (standard f f') y,hf,← inner_conj_symm,
    Submodule.starProjection_inner_eq_zero _ _ (Mark.invariant (hk f f') hy),map_zero]

theorem quarter_fixed {D : VonNeumannAlgebra H} {Ω : H}
    {u : Cyclic D Ω} {v : Cyclic D.commutant Ω} {X : ℕ → Row.self D}
    (hx : Tendsto (fun n => Row.quarter u v (X n)) atTop (𝓝 x)) :
    polar (standard u v) x = x := by
  apply tendsto_nhds_unique_of_eventuallyEq (((polar (standard u v)).continuous.tendsto _).comp hx) hx
  refine .of_forall fun n => ?_
  exact (Cross.star_test u v (X n).property.1).symm.trans
    (congrArg (fun A => Quarter.test u v A (π/2)) (X n).property.2)

include hk g hc in
theorem Normal.fixed (hx : Normal P W w hr x)
    (hW : Echo.Represents j (planeNet G.net (ball w r)) G.vacuum W) :
    J₁ x = x := by
  let : CompleteSpace K₀ := (show IsClosed (K₀ : Set H) from isClosed_closure).completeSpace_coe
  obtain ⟨V,hV,he,hj⟩ := Pose.move g w hr
  obtain ⟨e,_⟩ := g.disk
  let m := e.moved hV he
  obtain ⟨y,Y,hy,hl⟩ := hW m.cyclic m.dual
  have hz : J₁ (V.symm y) = V.symm y := by
    apply V.injective
    rw [← Pose.polar_move f f' m.cyclic m.dual he hV.fixed,
      V.apply_symm_apply,quarter_fixed hy]
  have hp : Normal P W w hr ((K₀).starProjection (V.symm y)) := by
    refine ⟨(K₀).starProjection_apply_mem _,fun b hb => ?_⟩
    have hv := Pose.transport hV he m.cyclic m.dual (Pose.unit g hc hk f f' hb)
    rw [hj] at hv
    rw [Quest.tested (P.mem (Mode.single s hb)),P.sample,← V.inner_map_map,V.apply_symm_apply,
      hl _ _ hv]
  rw [hx.unique g hp]
  exact project_fixed f f' hk hz

include hk g hc in
theorem Normal.closed (hx : Normal P W w hr x)
    (hW : Echo.Represents j (planeNet G.net (ball w r)) G.vacuum W) :
    x ∈ (LinearMap.range (Row.quarter f f')).topologicalClosure :=
  Filtered.dense f f' (hx.fixed f f' g hc hk hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
