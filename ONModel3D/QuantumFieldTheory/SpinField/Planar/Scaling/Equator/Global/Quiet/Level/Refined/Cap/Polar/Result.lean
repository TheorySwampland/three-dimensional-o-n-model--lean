module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Select.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import Mathlib.Tactic.Linarith

/-! Simultaneously calibrate the original disks and the shifted
polar disks using the actual vector, physical mesh and modular
reflection on each source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop (patch)
open Loop.Time
open Refined.Dyadic (Decays Disks)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hd : OnSource hν hS hp P (fun G ξ _ _ => Decays G ξ))
    (h : OnSource hν hS hp P (fun G ξ _ _ => Charges G ξ))
include hd h

theorem physical :
    OnSource hν hS hp P (fun G ξ F Δ => Select.Caps G ξ F Δ ∧ Select.Base G ξ F Δ ∧ Law G ξ F Δ) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (τ n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (τ n)
  have hm := scaled hν hS p P τ ht hl hn U hu W hW K hD hY
  have hg := Disk.rotations hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hs := Corner.circles hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hi := Strong.narrow hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨hv,hy⟩ := Read.Cut.atomic hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := q.pairs.exterior (Light.Plane.nested_le U hW) (ht.mono_left hu)
    q.unit q.planar q.outer
  have ho := Reading.eventually_ordinary q hf (fun _ => Sphere.vector_norm ..) hi
    (by linarith only [(prepare_dimension hν hS hp hP hΔ).2])
  have hj := MirrorCap.mirror hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hk := (MirrorCap.disk_pair hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY).1
  have he := hd hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hb := h hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  unfold Select.Caps Select.Base Law
  rw [← Filter.eventually_and,← Filter.eventually_and]
  filter_upwards [ho,hy,hj,he,hb] with T h₀ h₁ h₂ h₃ h₄
  have hv' : Source G _ _ Δ T := ⟨fun z hz =>
    ⟨⟨q.planar,q.circles⟩,hs,orbit_pos hz,h₁,hv⟩,q.unit,(Sphere.vector_norm ..),h₀,h₃,hk,h₂,hg,h₄⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht θ
    filter_upwards [Location.targets q hm θ] with u hu hz
    exact ⟨hv'.locate ht hz .north (hu hz _),hv'.locate ht hz .south (hu hz _)⟩
  · intro t ht θ
    filter_upwards [Location.targets q hm θ] with u hu hz
    exact hv'.locate ht hz .first (hu hz _)
  intro t ht θ hθ d hd
  filter_upwards [targets q hm hθ hd] with u hu hz hA
  exact hv'.shifted ht hz hd (hu hz.2) hA

theorem caps : OnSource hν hS hp P Select.Caps := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  exact (physical hν hS hp hd h hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY).1

theorem base : OnSource hν hS hp P Select.Base := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  exact (physical hν hS hp hd h hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY).2.1

theorem law : OnSource hν hS hp P Law := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  exact (physical hν hS hp hd h hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar
