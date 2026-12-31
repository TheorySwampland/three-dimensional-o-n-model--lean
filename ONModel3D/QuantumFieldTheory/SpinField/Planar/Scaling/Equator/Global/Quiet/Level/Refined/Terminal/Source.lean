module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Select.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import Mathlib.Tactic.Linarith

/-! Refinement with a common scale sequence for the auxiliary secants and the original table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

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


open Cap.Select (Caps)
open Refined.Dyadic (Secant integrated)

variable {Y : ℝ × ℝ → Set (Set ℂ)}

def Slopes (η : ℝ × ℝ → ℝ) (Y : ℝ × ℝ → Set (Set ℂ)) (G : Ground H) (ξ : ℝ → H)
    (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ t, Adapted G (ξ T) t Y → Secant η G (ξ T) t (capEnergy F Δ T)

theorem refined (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hsupp : tsupport η ⊆ patch)
    (hr : OnSource hν hS hp P (Reads η))
    (hd : OnSource hν hS hp P (fun G ξ _ _ => Decays G ξ))
    (ha : OnSource hν hS hp P Caps) (htest : Test Y)
    (hb : OnSource hν hS hp P (Slopes η Y)) :
    OnSource hν hS hp P (Level.Refined η) := by
  apply Reading.through_end hν hS hp hw hsupp hr
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r h G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS h hl hn hu hW ht
    (fun n => Real.exp_neg (τ n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS h hl hn hu hW ht fun n => Real.exp_neg (τ n)
  have hscale := scaled hν hS p P τ ht hl hn U hu W hW K hD hY
  have hg := Disk.rotations hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hs := Corner.circles hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hi := Strong.narrow hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨hv,hy⟩ := Read.Cut.atomic hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hdecay := hd hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := q.pairs.exterior (Light.Plane.nested_le U hW) (ht.mono_left hu)
    q.unit q.planar q.outer
  have ho := Reading.eventually_ordinary q hf (fun _ => Sphere.vector_norm ..) hi
    (by linarith only [(prepare_dimension hν hS hp hP hΔ).2])

  have hcaps := ha hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hsec := hb hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  filter_upwards [ho,hy,hdecay,hcaps,hsec] with T hm he hc' ha' hb' f hf
  obtain ⟨t,ht'⟩ := chosen hc' htest
  refine integrated hw hsupp (continuous_capEnergy _ _ _) ?_ (ha' t ht'.1) (hb' t ht') hf
  ·
    intro θ
    filter_upwards [Reading.almost_exact q hscale θ] with u hu hz n hn b hv'
    exact profile_eq ⟨⟨q.planar,q.circles⟩,hs,orbit_pos hz,he,hv⟩ q.unit hz (Sphere.vector_norm ..)
      hg (hm _ hz) hn (hu hz n) ht'.1.1 hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
