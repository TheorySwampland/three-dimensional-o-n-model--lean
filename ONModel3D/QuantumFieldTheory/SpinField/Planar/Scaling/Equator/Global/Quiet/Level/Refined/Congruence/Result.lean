module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Orbits
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import Mathlib.Tactic.Linarith

/-! Physical source data supply a single threshold for all
admissible mesh choices. The exceptional radii are taken only
after fixing the two orientations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hd : OnSource hν hS hp P (fun G ξ _ _ => Dyadic.Decays G ξ)) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop,
      ∀ t, Dyadic.Choices G (ξ T) t →
        Law (Slice.entropy G (ξ T) t) t ∧ Leg (Slice.entropy G (ξ T) t) t ∧
        Meet (Slice.entropy G (ξ T) t) t ∧ LegMeet (Slice.entropy G (ξ T) t) t) := by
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
  have hb := hd hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := q.pairs.exterior (Light.Plane.nested_le U hW) (ht.mono_left hu)
    q.unit q.planar q.outer
  have ho := hi.pole_estimates (by linarith only [(prepare_dimension hν hS hp hP hΔ).2]) zero_lt_one
  filter_upwards [ho,hy,hb] with T hm' he hc' t hc
  refine Bundle.orbits ⟨q,hm,?_,?_⟩ (supplied hg T) hc
  · intro z hz
    exact ⟨⟨⟨q.planar,q.circles⟩,hs,orbit_pos hz,he,hv⟩,ratio_mem hz,Sphere.vector_norm ..,
      q.unit,Reading.ordinary q hf (Sphere.vector_norm ..) hm' hz,hc' z hz⟩
  intro z hz A E hA hE
  exact inside q hf (Sphere.vector_norm ..) q.unit hm' hz hA hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
