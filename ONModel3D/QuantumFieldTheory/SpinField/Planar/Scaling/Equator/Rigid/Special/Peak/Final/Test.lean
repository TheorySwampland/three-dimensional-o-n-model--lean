module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Visit

/-! The limit used for a physical moment test can be taken
on any visiting subsequence in the chosen quiet family. The
quotient and the mirror comparison are measured at identical
samples and normalized by the same amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Set Stress.Fixed
open Peak Peak.Curvature Peak.Wall
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Scene

variable (s : Scene hν hS hp)

def Test {E : s.Correction} {w : Cutoff} {γ : ℝ} (G : Identity E w γ) : Prop :=
  ∀ x : ℕ → Sample, (∀ i, Sample.Valid E (x i)) →
    Tendsto (Sample.depth ∘ x) atTop atTop → Tendsto (Sample.ν ∘ x) atTop (𝓝 0) →
    ∀ P ∈ s.F, Tendsto (fun i => series ν S p (x i).j) atTop (𝓝 P) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (U B d : ℝ) (I : ℝ → ℝ),
      9*B^2 ≤ 18*U^2 ∧ Pairing I d U ∧
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ a > 0, Tendsto (fun i => G.quotient (x (k i)) t a)
        atTop (𝓝 (Peak.Curvature.response I d a))) ∧
      ∀ ε > 0, ∀ᶠ i in atTop, Shell.mirror ν (s.R.T.X (x (k i)).j) (terminal (x (k i)).j) ≤
        (B+ε)*Sample.size E (x (k i))

def Tests : Prop :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∀ r : Rates, s.Room r δ C₀ →
    ∀ {E : s.Correction}, E.β = s.initial.A.β →
      ∀ {w : Cutoff} {γ : ℝ} (G : Identity E w γ), G.diff = s.diff r → s.Test G

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
