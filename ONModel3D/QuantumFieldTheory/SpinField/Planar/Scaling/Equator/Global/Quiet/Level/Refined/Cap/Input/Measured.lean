module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Disk

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Removal.Result

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Input.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Select.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import Mathlib.Tactic.Linarith

/-! For all relevant aligned disks the physical input admits a
single magnetic coefficient and representatives on both sides. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Input

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop (patch)
open Loop.Ratio (radius)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time
open Refined.Dyadic (Decays Disks)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

open Set Metric

def Measured {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∃ (K : Submodule ℂ H) (_ : K.HasOrthogonalProjection), G.vacuum ∈ K ∧
    ∀ᶠ T in atTop, ξ T ∈ K ∧ ∀ z ∈ patch, ∀ t ∈ Ioo (1:ℝ) 2, ∀ (c : ℂ) (b : ℝ),
      Target (Table.net G z) (radius z) c b → Select.Aligned (radius z) t (ball c b) →
      Input.Disk (Table.net G z) K (ξ T) G.vacuum (radius z) t c b

theorem measured : OnSource hν hS hp P (fun G ξ _ _ => Measured G ξ) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (τ n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (τ n)
  have hm := scaled hν hS p P τ ht hl hn U hu W hW K hD hY
  have hs := Corner.circles hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hi := Strong.narrow hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨hv,hy⟩ := Read.Cut.atomic hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := q.pairs.exterior (Light.Plane.nested_le U hW) (ht.mono_left hu)
    q.unit q.planar q.outer
  have ho := Reading.eventually_ordinary q hf (fun _ => Sphere.vector_norm ..) hi
    (by linarith only [(prepare_dimension hν hS hp hP hΔ).2])
  have hr := slit hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨u,J,c₀,d,_,_,_,hξ,hc₀,hg⟩ := setup hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  let L := Scalar.generated (Scalar.generators J c₀)
  have hL : IsClosed (L : Set (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu))) := isClosed_closure
  let : CompleteSpace L := hL.completeSpace_coe
  have he := Removal.decays hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have m : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  have hd' := Read.Dyadic.detects m hs hr
  refine ⟨L,inferInstance,(hg 1 one_pos).1.vacuum,?_⟩
  filter_upwards [ho,hy,he,eventually_ge_atTop 1] with T h₀ h₁ h₂ hT
  refine ⟨hξ T hT,fun z hz t h₃ c b hb ha' => ?_⟩
  have hp' := orbit_pos hz
  obtain ⟨_,h₅⟩ := hg _ hp'
  exact Input.disk h₅ ⟨m,hs,hp',h₁,hv⟩ (Sphere.vector_norm ..) (h₀ z hz)
    (hd'.placed hp') (Rail.rings m hs hr hp') hc₀ (zero_lt_one.trans h₃.1) ha'
    (Target.pairs q hm hp' hb) (h₂ z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Input
