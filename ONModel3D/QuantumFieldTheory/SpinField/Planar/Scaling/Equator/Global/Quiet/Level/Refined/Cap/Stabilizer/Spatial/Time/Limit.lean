module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Unique

/-! A self-adjoint quarter approximation determines a polar-fixed vector on the unit disk whose real matrix elements agree with the observed radial row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space)
open Scalar (Test)
open Stress (Tensor)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ θ : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {B : Tensor}

open Selection.Letter.Packet.Field
open Channel (output)
open Cayley (Far)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open Cap.Cross (Leg)
open Stress.Insertion.Radial (spatial)

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {x Ω y z : H}
    {U : Motion H} {M : VonNeumannAlgebra H}
    {u : Cyclic M Ω} {v : Cyclic M.commutant Ω}
    {p₁ : ℝ × ℝ} {T t : ℝ} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
    {s : Radial.System Q Δ}

local notation "D" => planeNet G.net (ball 0 1)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

open UniqueCFT.Modular (polar polarReal standard conjugation_inner polar_twice)
open Stress.Insertion.Radial (spatial_inner)
local notation "B₀" => Stress.reflection (QFTInfra.CFT.axis 0)

variable (hR : Time.Real G j d) (P : Mode.Embedding s d j)
    (f : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (g : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    {l m : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}

local notation "J" => polar (standard f g)
local notation "Z" => spatial G₀ Δ B₀

open Scalar (generated generators Placement)
open Pose (near)
variable {A : Test Q c → ℂ} {w : ℂ} {ρ : ℝ} {hρ : 0 < ρ}
    {k : Keeps Q Level.Even.Sign.antipode}

local notation "Dρ" => planeNet G.net (ball w ρ)

theorem limit {Y : ℕ → Row.self M}
    (h : Tendsto (fun n => Row.quarter u v (Y n)) atTop (𝓝 z)) :
    polar (standard u v) z = z := by
  apply tendsto_nhds_unique_of_eventuallyEq (((polar (standard u v)).continuous.tendsto _).comp h) h
  refine .of_forall fun n => ?_
  exact (Cross.star_test u v (Y n).property.1).symm.trans
    (congrArg (fun B => Quarter.test u v B (_root_.Real.pi/2)) (Y n).property.2)

theorem witness (g : Placement G j U d k) (hc : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (hA : Echo.Represents j Dρ G.vacuum A)
    (hu : Mode.Reads s d A w hρ l) (P : Mode.Embedding s d j) :
    ∃ (f : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (g : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum) (z : H),
      polar (standard f g) z = z ∧ ∀ y ∈ Mode.core s c, ⟪z,P.map y⟫_ℝ = ⟪l,y⟫_ℝ := by
  obtain ⟨V,hV,he,hj⟩ := Pose.move g w hρ
  obtain ⟨e,_⟩ := g.disk
  let m := e.moved hV he
  obtain ⟨y,Y,hy,hl⟩ := hA m.cyclic m.dual
  refine ⟨e.cyclic,e.dual,V.symm y,?_,?_⟩
  · apply V.injective
    rw [← Pose.polar_move e.cyclic e.dual m.cyclic m.dual he hV.fixed,
      V.apply_symm_apply,limit hy]
  intro v hv
  refine Mode.on_core s (A := (innerSL ℝ (V.symm y)).comp P.map) (B := innerSL ℝ l) hv ?_
  intro a ha
  obtain ⟨b,rfl⟩ := Port.onto d w hρ a
  have h := Pose.transport hV he m.cyclic m.dual (Pose.unit g hc hk e.cyclic e.dual ha)
  rw [hj] at h
  change (⟪V.symm y,P.map (output s false ha)⟫_ℂ).re = ⟪l,output s false ha⟫_ℝ
  rw [P.sample,← V.inner_map_map,V.apply_symm_apply,hl _ _ h,hu.observe _ ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
