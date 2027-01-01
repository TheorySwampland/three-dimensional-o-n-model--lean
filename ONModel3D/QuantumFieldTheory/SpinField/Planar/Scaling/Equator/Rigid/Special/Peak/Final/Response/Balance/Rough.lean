module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Balance.Final
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Trimmed

/-! A rough estimate may pay arbitrary powers of the field length at
each order. The exponent in the other variables is fixed in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped ContDiff

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Balance

variable {s : Scene hν hS hp} {r : Rates}
    {δ θ A B : ℝ}

def RoughEstimate (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2)) (k : ℕ)
    (D κ P Y K N ξ : ℝ) :=
  ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ B ρ L c x, Range B ρ L c x (r.b_f*M/100) →
      ∀ (Ω : Point 2 → Point 2 → ℝ) g, ContDiff ℝ ∞ (Function.uncurry Ω) →
      (∀ v, ‖v‖ ≤ 1 → Shape B ρ L c (Ω v)) → Directions (k+1) D B Ω →
      Test B x g → ∀ J, Suitable F B c J → ∀ i,
        let f := fun v => readWeighted F w (Ω v) g J i
        ContDiff ℝ ∞ f ∧ Polar.High k f
          (measure (s.size z) B κ K L Y * exp (P*profile ρ c x))

def Rough (s : Scene hν hS hp) :=
  ∃ P ≥ (1:ℝ), ∀ k : ℕ, 7 ≤ k → ∃ C₀ ≥ (1:ℝ), ∃ Y ≥ (1:ℝ),
    ∀ D ≥ (1:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1,
      ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ κ > (0:ℝ), ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), RoughEstimate s r O k D κ P Y K N ξ

theorem relax (h : s.Room r δ A) (hd : δ ≤ θ) (ha : B ≤ A) : s.Room r θ B :=
  ⟨⟨h.exponent.1,h.exponent.2.trans hd⟩,h.width,
   ⟨h.outer.1,h.outer.2.trans (mul_le_mul_of_nonneg_right hd h.exponent.1.le)⟩,
   ⟨h.inner.1,h.inner.2.trans (mul_le_mul_of_nonneg_right hd h.outer.1.le)⟩,
   ⟨h.field.1,h.field.2.trans (mul_le_mul_of_nonneg_right hd h.inner.1.le)⟩,
   ⟨h.sensor.1,h.sensor.2.trans (mul_le_mul_of_nonneg_right hd h.field.1.le)⟩,
   ⟨h.annulus.1,h.annulus.2.trans (mul_le_mul_of_nonneg_right hd h.sensor.1.le)⟩,
   ha.trans h.factor⟩

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
