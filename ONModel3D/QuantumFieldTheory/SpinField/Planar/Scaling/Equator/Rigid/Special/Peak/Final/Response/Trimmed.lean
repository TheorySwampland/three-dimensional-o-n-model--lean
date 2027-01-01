module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed

/-! Estimate the local profile derivatives on a common neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped ContDiff

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def MixedAt (s : Scene hν hS hp) :=
  ∃ C₀ ≥ (1:ℝ), ∃ ε > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ k : ℕ,
    ∀ D ≥ (1:ℝ), ∀ m : ℕ, ∃ δ ∈ Ioc (0:ℝ) 1,
      ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ κ > (0:ℝ), ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), MixedEstimate s r O k m D ε κ C K N ξ

def ShortShape (B ℓ : ℝ) (Ω : Point 2 → ℝ) :=
  (∀ y, ‖y‖ ≤ 4*ℓ → |Ω y - log B| ≤ 10) ∧
  ∀ y z, ‖y‖ ≤ 4*ℓ → ‖z‖ ≤ 4*ℓ → dist y z ≤ B →
    |Ω y - Ω z| ≤ 100 * (dist y z / B)^(1/8:ℝ)

def ShortDirections (D B ℓ : ℝ) (Ω : Point 2 × ℝ → Point 2 → ℝ) :=
  ∀ v, ‖v‖ ≤ 1 → ∀ j : ℕ, 0 < j → j ≤ 8 → ∀ V : Fin j → Point 2 × ℝ,
    (∀ i, ‖V i‖ ≤ 1) →
    let d := fun y => iteratedFDeriv ℝ j (fun t => Ω t y) v V
    (∀ y, ‖y‖ ≤ 4*ℓ → |d y| ≤ D) ∧
      ∀ y z, ‖y‖ ≤ 4*ℓ → ‖z‖ ≤ 4*ℓ → |d y - d z| ≤ D * (dist y z / B)

def ShortEstimate (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2))
    (D P K N ξ : ℝ) :=
  ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ B ∈ Icc (1/2:ℝ) 10, ∀ L c x, Range B 1 L c x (r.b_f*M/100) →
      ∀ ℓ ≥ (10^4:ℝ), ℓ^2 ≤ L → ‖c‖ ≤ ℓ/10^4 → ‖x‖ ≤ ℓ/10^4 →
      ∀ (Ω : Point 2 × ℝ → Point 2 → ℝ) g, ContDiff ℝ ∞ (Function.uncurry Ω) →
      (∀ v, ‖v‖ ≤ 1 → ShortShape B ℓ (Ω v)) → ShortDirections D B ℓ Ω →
      Test B x g → ∀ i (j : ℕ), j ≤ 7 → ∀ V : Fin j → Point 2 × ℝ, (∀ i, ‖V i‖ ≤ 1) →
        |iteratedFDeriv ℝ j (fun v => read F (shrink w ℓ) (Ω v) g i) 0 V| ≤
          K*(s.size z)^2*ℓ^P

def Short (s : Scene hν hS hp) :=
  ∃ C₀ ≥ (1:ℝ), ∃ P ≥ (1:ℝ), ∀ D ≥ (1:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1,
    ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), ShortEstimate s r O D P K N ξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
