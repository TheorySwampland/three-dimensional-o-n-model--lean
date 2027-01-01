module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Angle

/-! Dilate the Euclidean generator before applying the strip law.
This keeps the actual row in its original disk throughout the boost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Critical Critical.Interaction Filter Set MeasureTheory
open Planar.Recovery.Plane (space)
open NonGaussian (betaChi)
open Scalar (Test)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Channel (output)
open Cayley (Far)
open Stress.Insertion.Radial (flow turn)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ r t m : ℝ} {d : Scalar.Law Q c Δ} {b : Test Q c}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {s : Radial.System Q Δ} {U : Set ℝ}

local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "fₜ" => Stress.Insertion.Radial.flow (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ

variable {L : ℝ → Uniqueness.Rank.Radial.Wall.Read.space Q Δ →L[ℝ] ℂ}
    {V : Uniqueness.Rank.Radial.Wall.Read.space Q Δ →L[ℝ]
      Uniqueness.Rank.Radial.Wall.Read.space Q Δ} {C : ℝ}
    (h : Joint Q) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

open Complex (I)

include h hν hS hp hQ

theorem sample (ho : IsOpen U) (ht : t ∈ U) (hd : Orbit s d U L)
    (hr : r ∈ Ioc (0:ℝ) 1)
    (hv : ∀ x : E, HasDerivAt (fun θ => Stress.Insertion.Radial.turn K₀ Δ 0 2 θ (fₜ r x)) (V x) 0)
    (hb : Far b) :
    HasDerivAt (fun a => L a (fₜ r (output s false hb)))
      (I * L t (V (output s false hb))) t := by
  have ha := Cayley.farther d hb hr
  obtain ⟨F,hF,h₀,hθ⟩ := hd _ ha
  have he := Mode.farther s h d false hb hr
  have hk := (L t).hasFDerivAt.comp_hasDerivAt 0 (hv (output s false hb))
  refine axes (hF (-t)) ?_ ?_ hk
  · filter_upwards [ho.mem_nhds ht] with a h₁
    rw [← he]
    exact h₀ a h₁
  filter_upwards [hθ] with θ h₁
  obtain ⟨hg,h₂⟩ := h₁
  have hm := h₂ (Mode.rotated d ha hg) t ht
  rw [Mode.angle s hν hS hp hQ d ha hg,he] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
