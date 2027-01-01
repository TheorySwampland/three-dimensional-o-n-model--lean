module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Extension

/-! The derivative on a radially contracted vector is controlled
by a bounded velocity on its uncontracted argument. This extends
the orbit identity to the whole closed real span. -/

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

theorem dense (ho : IsOpen U) (ht : t ∈ U) (hd : Orbit s d U L)
    (hL : ∀ t ∈ U, ‖L t‖ ≤ C) (hr : r ∈ Ioc (0:ℝ) 1)
    (hv : ∀ x : E, HasDerivAt (fun θ => Stress.Insertion.Radial.turn K₀ Δ 0 2 θ (fₜ r x)) (V x) 0)
    {x : E} (hx : x ∈ Mode.core s c) :
    HasDerivAt (fun a => L a (fₜ r x)) (I * L t (V x)) t := by
  let D (a : ℝ) : E →L[ℝ] ℂ := I • (L a).comp V
  have hD (a : ℝ) (ha : a ∈ U) : ‖D a‖ ≤ C*‖V‖ := by
    have hb := ((L a).opNorm_comp_le V).trans
      (mul_le_mul_of_nonneg_right (hL _ ha) (norm_nonneg V))
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ((L a).comp V)) ?_).trans hb
    intro z
    change ‖I * (L a).comp V z‖ ≤ _
    rw [norm_mul,Complex.norm_I,one_mul]
    exact ((L a).comp V).le_opNorm z
  refine extend (L := fun a => (L a).comp (fₜ r))
    (X := Set.range (Mode.samples s c)) ho hx ?_ hD ht
  rintro _ ⟨⟨b,hb⟩,rfl⟩ a ha
  exact sample h hν hS hp hQ ho ha hd hr hv hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
