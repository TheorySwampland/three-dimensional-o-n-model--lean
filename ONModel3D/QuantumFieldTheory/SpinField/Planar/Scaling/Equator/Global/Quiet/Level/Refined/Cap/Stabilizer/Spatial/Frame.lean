module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Orthogonal

/-! The physical embedding intertwines a disk symmetry with the matching orthogonal action on the radial subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial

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

structure Realizes (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (c : ℝ)
    (U : Motion H) (B : Tensor) : Prop extends Preserves G U where
  orthogonal : Bᵀ * B = 1
  test : ∀ a : Test Q c, ∃ b : Test Q c,
    (∀ x, b.f x = a.f (Bᵀ *ᵥ x)) ∧ U (j a.wave) = j b.wave

theorem exterior (hB : Bᵀ * B = 1) (ha : Far a)
    (he : ∀ x, b.f x = a.f (Bᵀ *ᵥ x)) : Far b := by
  have hs : tsupport ⇑b.f ⊆ (Bᵀ).mulVec ⁻¹' tsupport ⇑a.f := by
    refine closure_minimal ?_
      ((isClosed_tsupport _).preimage (Matrix.mulVecLin Bᵀ).toContinuousLinearMap.continuous)
    intro y hy
    change b.f y ≠ 0 at hy
    rw [he] at hy
    exact subset_closure hy
  intro y hy
  have hh : 1 < Cayley.height (Bᵀ *ᵥ y) := ha _ (hs hy)
  rwa [Mode.height (Stress.Shear.Net.Law.transpose_orthogonal B hB)] at hh

variable (w : Realizes G j c U B)
include hν hS hp hQ w

theorem Realizes.stable (d : Scalar.Law Q c Δ) {l : E} (hl : l ∈ Mode.core s c) :
    spatial G₀ Δ B l ∈ Mode.core s c := by
  let L := (Mode.core s c).comap (spatial G₀ Δ B).toLinearMap
  have hc : IsClosed (L : Set E) := (Mode.closed s c).preimage (spatial G₀ Δ B).continuous
  suffices h : Mode.core s c ≤ L from h hl
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  change spatial G₀ Δ B (output s false ha) ∈ Mode.core s c
  obtain ⟨b,he,_⟩ := w.test a
  have hb := exterior w.orthogonal ha he
  rw [← Mode.orthogonal s hν hS hp hQ d w.orthogonal ha hb he]
  exact Mode.single s hb

theorem Realizes.intertwine (r : Echo.Sample G j d hΔ hT x p₁ t)
    (P : Mode.Embedding s d j) {l : E} (hl : l ∈ Mode.core s c) :
    U (P.map l) = P.map (spatial G₀ Δ B l) := by
  refine Mode.on_core s (A := (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    P.map) (B := P.map.comp (spatial G₀ Δ B)) hl ?_
  intro a ha
  change U (P.map (output s false ha)) = P.map (spatial G₀ Δ B (output s false ha))
  obtain ⟨b,he,hv⟩ := w.test a
  have hb := exterior w.orthogonal ha he
  rw [← Mode.orthogonal s hν hS hp hQ d w.orthogonal ha hb he]
  exact sample r P w.toPreserves ha hb hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial
end
