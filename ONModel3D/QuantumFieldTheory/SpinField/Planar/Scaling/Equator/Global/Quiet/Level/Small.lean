module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum

/-! The uniform angular tail of the spherical source on a physical net. The
net is local and does not see circles, and every unit vector has the chain
rule, so only three facts about the source remain: it is invariant under
rotations, its tables exist, and two charges with a short base are small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set StatisticalMechanics
open Loop (patch)
open Loop.Time
open Planar.Recovery.Plane (Realization)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The source state is invariant under rotations about the origin. -/
def Turns (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∀ T, Round (ξ T) (planeNet G.net)

/-- The tables of all strong sources exist on the late dyadic meshes. -/
def Reads (η : ℝ × ℝ → ℝ) (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∀ᶠ j₀ : ℕ in atTop, ∀ᶠ T in atTop, ∀ j ≥ j₀, Readable (ξ T) (planeNet G.net) η (2^j)

/-- The two charges with a short base are summable in the ratio of the
mesh to the length of the source, and vanish at each fixed ratio. -/
def Small (η : ℝ × ℝ → ℝ) (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∃ (s : ℝ → ℤ) (g : ℤ → ℝ), Summable g ∧ ∀ᶠ j₀ : ℕ in atTop,
    (∀ᶠ T in atTop, ∀ j ≥ j₀, stepCost (ξ T) (planeNet G.net) η (2^j) ≤ g (j - s T)) ∧
    ∀ k : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ j ≥ j₀, (j:ℤ) - s T = k →
      stepCost (ξ T) (planeNet G.net) η (2^j) ≤ ε

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} {η : ℝ × ℝ → ℝ}

/-- The three facts about the source give the uniform angular tail. -/
theorem tailed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hη : tsupport η ⊆ patch) (hn : 0 ≤ η) (h₁ : OnSource hν hS hp P Turns)
    (h₂ : OnSource hν hS hp P (Reads η)) (h₃ : OnSource hν hS hp P (Small η)) :
    OnSource hν hS hp P (Tail η) := by
  intro hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hR
  have ht₁ := h₁ hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  have ht₂ := h₂ hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  obtain ⟨s,g,hg,ht₃⟩ := h₃ hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  obtain ⟨j₀,h₂,hb,h0⟩ := (ht₂.and ht₃).exists
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  refine tail_of_cost ⟨q.planar,q.circles⟩ hη hn ?_ hg hb h0
  filter_upwards [h₂] with T hT
  exact ⟨UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..),ht₁ T,hT⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
