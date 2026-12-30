module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Link

/-! The identities on the plane record precede any localization or
spatial splitting. They can be used in the construction of the net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm

open Critical Filter MeasureTheory
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Length (Band)
open Recovery.Plane (space vacuum)
open Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

structure ReadingLaw (ρ : Measure Ξ) (β : ℕ → Band) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (G : Ξ → Field 2)
    (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)
    (J : space μ →ₗᵢ[ℂ] Hilbert β hv ht) : Prop where
  j_vacuum : J (Recovery.Plane.vacuum μ) = origin β hv ht
  represented_along : ∀ (b : ℕ → Reading) (x : space μ) {X : Field 2 → ℝ},
    (⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ)) →
    Tendsto (fun n => ∫ ξ, ((b n).value (π n ξ) - X (G ξ))^2 ∂ρ) U (𝓝 0) →
    Magnetic.op V b (Ultra.vector V (state β)) = realize β hv ht (J x)

variable {ρ : Measure Ξ} {β : ℕ → Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {hv : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}
    {J : space μ →ₗᵢ[ℂ] Hilbert β hv ht}

theorem Link.law (l : Link ρ β μ π G hv ht J) : ReadingLaw ρ β μ π G hv ht J :=
  ⟨l.j_vacuum, l.represented_along⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm
end
