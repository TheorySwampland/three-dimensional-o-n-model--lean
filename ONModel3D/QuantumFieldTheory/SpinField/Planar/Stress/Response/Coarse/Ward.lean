module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Ward

/-! Error bounds for the smoothed two-window identity. A single spacing
controls every sufficiently fine lattice, with no common lower bound
required on their mesh sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Displacement


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {U : Network} {A ε₁ ε₂ D₁ D₂ : ℝ}

/-- Coarse expansion with the two root errors and the cutoff tail. -/
def Expansion (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (U : Network) (A : ℝ) : Prop :=
  ∀ u : Test, ∃ (R : Local.Region u) (Y Z : ℝ → ℕ → Site → Observable),
    Initial R ν A 1 Local.Odd Y ∧ Initial R ν A 2 (Local.Centered ν) Z ∧
    ∃ c C q : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      |Smoothing.translation ν z (mesh n) u h -
        (Smoothing.response ν z (Mesh.physical U (fun _ => h) A) n u h +
          R.total ν z n h (Y h n) + R.total ν z n h (Z h n))| ≤
        C * (h ^ (-q) * Real.exp (-(c * depth A h)))

theorem Expansion.smoothed (he : Expansion ν z U A)
    (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν) (hp : SpinPrediction z)
    (hA : 1 < A) (htw : Current.BoundedTwist) (hdet : Shell.Detects ν)
    (ho : OddGain ν ε₁ D₁) (hv : EvenGain ν ε₂ D₂)
    (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (hd₁ : 0 < D₁) (hd₂ : 0 < D₂) (u : Test) :
    Error (fun h n => Smoothing.response ν z (Mesh.physical U (fun _ => h) A) n u h -
      Smoothing.translation ν z (mesh n) u h) := by
  obtain ⟨R, Y, Z, hy, hz, c, C, q, hc, hC, herr⟩ := he u
  have hY := hy.error (Local.odd_wall_gain hν htw hdet ho h₁ hd₁)
    (by positivity) (ε := ε₁) (by push_cast; ring) h₁ hν hw hp
  have hZ := hz.error (Local.even_wall_gain hν htw hdet hv h₂ hd₂)
    (by positivity) (ε := ε₂) (by push_cast; ring) h₂ hν hw hp
  have htotal : Error (fun h n => Smoothing.translation ν z (mesh n) u h -
      (Smoothing.response ν z (Mesh.physical U (fun _ => h) A) n u h +
        R.total ν z n h (Y h n) + R.total ν z n h (Z h n))) := by
    refine ⟨C, 1, hC, zero_lt_one, ?_⟩
    filter_upwards [herr, tail hA hc q] with h hh hb
    filter_upwards [hh] with n hn
    rw [Real.rpow_one]
    exact hn.trans (mul_le_mul_of_nonneg_left hb hC.le)
  exact ((htotal.add hY).add hZ).neg.congr fun h n => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse
end
