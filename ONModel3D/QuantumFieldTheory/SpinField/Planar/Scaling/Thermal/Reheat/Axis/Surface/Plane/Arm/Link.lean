module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Local

/-! The magnetic record and the vacuum sector are represented by the
same sequence of finite measurements. The localization hypothesis is
stated for the very same isometry into the finite-patch ultraproduct. -/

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

structure Link (ρ : Measure Ξ) (β : ℕ → Band) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (G : Ξ → Field 2)
    (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)
    (J : space μ →ₗᵢ[ℂ] Hilbert β hv ht) : Prop where
  ambient : Light.Symmetry.Ambient (origin β hv ht) (localNet β hv ht)
  separable : TopologicalSpace.SeparableSpace (Hilbert β hv ht)
  localized : ∀ {D : Set ℂ} {P : Light.Patch}, IsOpen D → Sweep.Window D →
    (∀ᶠ p in V, P.bits p ⊆ Patch.total p) →
    (∀ᶠ p : Index in V, Lower.Contact.test t (fun _ => (1,0)) D p.1 p.2.1 ⊆ P p.1 p.2.1) →
    Recover.Localized V (realize β hv ht) P (localNet β hv ht D)
  j_vacuum : J (Recovery.Plane.vacuum μ) = origin β hv ht
  represented_along : ∀ (b : ℕ → Reading) (x : space μ) {X : Field 2 → ℝ},
    (⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ)) →
    Tendsto (fun n => ∫ ξ, ((b n).value (π n ξ) - X (G ξ))^2 ∂ρ) U (𝓝 0) →
    Magnetic.op V b (Ultra.vector V (state β)) = realize β hv ht (J x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm
end
