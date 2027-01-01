module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Trimmed

/-! The truncation error after six mixed derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped ContDiff

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def TrimError (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2)) (m : ℕ)
    (D P K N ξ : ℝ) :=
  ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ B ∈ Icc (1/2:ℝ) 10, ∀ L c x, Range B 1 L c x (r.b_f*M/100) →
      ∀ ℓ ≥ (10^4:ℝ), ℓ^2 ≤ L → ‖c‖ ≤ ℓ/10^4 → ‖x‖ ≤ ℓ/10^4 →
      ∀ (Ω : Point 2 → Point 2 → ℝ) g, ContDiff ℝ ∞ (Function.uncurry Ω) →
      (∀ v, ‖v‖ ≤ 1 → Shape B 1 L c (Ω v)) → Directions 14 D B Ω →
      Test B x g → ∀ i (j : ℕ), j ≤ 6 → ∀ V : Fin j → Point 2, (∀ i, ‖V i‖ ≤ 1) →
        |iteratedFDeriv ℝ j (fun v => read F w (Ω v) g i) 0 V -
          iteratedFDeriv ℝ j (fun v => read F (shrink w ℓ) (Ω v) g i) 0 V| ≤
            K*(s.size z)^2*L^P/ℓ^m

def TrimControl (s : Scene hν hS hp) :=
  ∃ C₀ ≥ (1:ℝ), ∃ P ≥ (1:ℝ), ∀ D ≥ (1:ℝ), ∀ m : ℕ, ∃ δ ∈ Ioc (0:ℝ) 1,
    ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), TrimError s r O m D P K N ξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
