module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Physical.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import Mathlib.Tactic.Linarith

/-! One sufficiently large source parameter supplies all table and local mesh hypotheses simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Witness

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set
open Loop (patch latitude Weight)
open Loop.Time
open Refined.Dyadic (Decays Matches profile_eq)
open Loop.Ratio (radius)
open Physical (core hull)
open Reading (EndValue ExactAt Ordinary arcMean)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {F : ℝ → ℝ} {Δ T b : ℝ}
    {η t : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {n : ℕ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}



def TableReady (G : Ground H) (x : H) :=
  Uniform G x ∧ ∀ z ∈ patch, Tail.Ready G x (orbit z) (radius z)

theorem tables (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop, TableReady G (ξ T)) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r h G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS h hl hn hu hW ht
    (fun n => Real.exp_neg (τ n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS h hl hn hu hW ht fun n => Real.exp_neg (τ n)
  have hs := Corner.circles hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hi := Strong.narrow hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨hv,hy⟩ := Read.Cut.atomic hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hdecay := four hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := q.pairs.exterior (Light.Plane.nested_le U hW) (ht.mono_left hu)
    q.unit q.planar q.outer
  have ho := Reading.eventually_ordinary q hf (fun _ => Sphere.vector_norm ..) hi
    (by linarith only [(prepare_dimension hν hS hp hP hΔ).2])

  filter_upwards [ho,hy,hdecay] with T hm he hc'
  refine ⟨hc',fun z hz => ⟨⟨⟨q.planar,q.circles⟩,hs,orbit_pos hz,he,hv⟩,
    q.unit,Sphere.vector_norm ..,ratio_mem hz,hm _ hz,?_⟩⟩
  intro n R hR
  obtain ⟨C,γ,hC,hγ,h₀⟩ := hc' n R hR
  exact ⟨C,γ,hC,hγ,h₀.mono fun _ hw => hw z hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Witness
end
