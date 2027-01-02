module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source

/-! The calibrated physical realization supplies all cap charges for every primary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open Planar.Recovery.Plane (space)
open Selection.Letter.Packet.Field
open Scalar (generated generators)
open Loop.Ratio (radius)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {c Δ t T b δ i o ρ : ℝ}
    {z : ℝ × ℝ} {w : ℂ} {e : Scalar.Law Q c Δ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
local notation "M₀" => Table.net G z
local notation "K₀" => generated (generators j c)

open Rigid.Special (primaryLaws)
open Equator.Quiet.Level (OnSource)

theorem charges (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp Q (fun G ξ _ _ => Charges G ξ) := by
  intro hQ Δ hd hc τ ht hl hn U hu V hv ρ hρ x X r ha G K hD hY
  have s := Rigid.Special.Interior.system hν hS hp hQ hd hc
  obtain ⟨h,j,c,e,hΔ,⟨A⟩,hr⟩ := Cone.records hν hS hp hQ Δ hd hc τ ht hl hn U hu V hv
    ρ hρ x X r K hD hY
  let _ := h
  unfold Charges
  filter_upwards [hr] with T hT z hz t ht'
  obtain ⟨_,m⟩ := hT
  exact charged hν hS hp hQ hn s A (m z hz t ht')

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ∀ P ∈ primaryLaws ν S p, OnSource hν hS hp P (fun G ξ _ _ => Charges G ξ) :=
  fun _ _ => charges hν hS hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar
end
