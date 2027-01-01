module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! The moving profile is differentiated while the site multiplier stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open QFTInfra.Foundation (Point)
open scoped ContDiff

def mixedScale (a B ρ L κ C : ℝ) :=
  a^2 * (B^2)⁻¹ * ρ^(21/10:ℝ) * (B^κ+B^(-κ)) * (C*L^C)

def MixedPrice (m : ℕ) (C K ε κ a B ρ L : ℝ) (c x : Point 2) (v : ℝ) : Prop :=
  let U := mixedScale a B ρ L κ C
  |v| ≤ K * U * (depth c)^(-3-ε) ∧
  |v| ≤ K * U * (depth c)^C * (depth x)^(-(12/5:ℝ)) ∧
  (ρ = 1 → min ‖c‖ ‖x-c‖ ≤ 5*L →
    |v| ≤ K * U * ((depth c)*(depth x))^C / min (depth x) L ^ m)

def Directions (k : ℕ) (D B : ℝ) (Ω : Point 2 → Point 2 → ℝ) :=
  ∀ v, ‖v‖ ≤ 1 → ∀ j : ℕ, 0 < j → j ≤ k → ∀ V : Fin j → Point 2,
    (∀ i, ‖V i‖ ≤ 1) →
    let d := fun y => iteratedFDeriv ℝ j (fun t => Ω t y) v V
    (∀ y, |d y| ≤ D) ∧ ∀ y z, |d y - d z| ≤ D * (dist y z / B)

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def MixedEstimate (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2)) (k m : ℕ)
    (D ε κ C K N ξ : ℝ) :=
  ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ B ρ L c x, Range B ρ L c x (r.b_f*M/100) →
      ∀ (Ω : Point 2 → Point 2 → ℝ) g, ContDiff ℝ ∞ (Function.uncurry Ω) →
      (∀ v, ‖v‖ ≤ 1 → Shape B ρ L c (Ω v)) → Directions k D B Ω →
      Test B x g → ∀ J, Suitable F B c J → ∀ i (j : ℕ), j ≤ 6 →
      ∀ V : Fin j → Point 2, (∀ i, ‖V i‖ ≤ 1) →
      MixedPrice m C K ε κ (s.size z) B ρ L c x
        (iteratedFDeriv ℝ j (fun v => readWeighted F w (Ω v) g J i) 0 V)

def Mixed (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ ε > (0:ℝ),
    ∃ C ≥ (1:ℝ), ∃ k : ℕ, ∀ D ≥ (1:ℝ), ∀ m : ℕ,
      ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ κ > (0:ℝ), ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), MixedEstimate s r O k m D ε κ C K N ξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
