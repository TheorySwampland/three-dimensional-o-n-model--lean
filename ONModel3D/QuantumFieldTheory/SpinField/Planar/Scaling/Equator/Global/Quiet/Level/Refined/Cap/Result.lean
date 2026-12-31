module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm

/-! On an actual physical grid the modular calibration identifies
both polar endpoints and the zero-length tube on the same mesh. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop (patch)
open Loop.Ratio (radius)
open Loop.Time
open Physical (arc core hull)
open Refined.Dyadic (Caps Choices region)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

def Traces (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∀ᶠ T in atTop, ∀ t, Choices G (ξ T) t → ∀ θ : ℝ, ∀ᵐ r : ℝ,
    (θ,r) ∈ patch → ∀ i : Location, i.measured G (ξ T) t (θ,r)

def Base (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ t, Choices G (ξ T) t → ∀ θ : ℝ, ∀ᵐ r : ℝ,
    (θ,r) ∈ patch → region G (ξ T) t (θ,r) (arc 0 0 (radius (θ,r))) = capEnergy F Δ T r

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : OnSource hν hS hp P (fun G ξ _ _ => Traces G ξ))
include h

theorem calibrated_grid :
    OnSource hν hS hp P (fun G ξ F Δ => Caps G ξ F Δ ∧ Base G ξ F Δ) := by
  intro hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (τ n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (τ n)
  have hg := Disk.rotations hν hS hp hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hs := Corner.circles hν hS hp hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨hv,hy⟩ := Read.Cut.atomic hν hS hp hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hm := MirrorCap.mirror hν hS hp hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hj := (MirrorCap.disk_pair hν hS hp hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY).1
  have hb := h hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  unfold Caps Base
  apply Filter.eventually_and.mp
  filter_upwards [hm,hy,hb] with T hc' hT he
  have hx := Sphere.vector_norm r hν hS hp ha hl hd hu (Light.Plane.nested_le U hW) ht
    (fun n => Real.exp_neg (τ n)) T
  constructor
  · intro t ht θ
    filter_upwards [he t ht θ] with u he' hz
    have hq : Surface.State G _ (orbit (θ,u)) :=
      ⟨⟨q.planar,q.circles⟩,hs,orbit_pos hz,hT,hv⟩
    exact ⟨Location.north.value hq hx hz ht hj hg hc' (he' hz _),
      Location.south.value hq hx hz ht hj hg hc' (he' hz _)⟩
  intro t ht θ
  filter_upwards [he t ht θ] with u he' hz
  exact Location.first.value ⟨⟨q.planar,q.circles⟩,hs,orbit_pos hz,hT,hv⟩ hx hz ht hj hg hc' (he' hz _)

theorem caps : OnSource hν hS hp P Caps := by
  intro hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  exact (calibrated_grid hν hS hp h hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY).1

theorem base : OnSource hν hS hp P Base := by
  intro hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  exact (calibrated_grid hν hS hp h hP Δ hd hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
