module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Network
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

/-! The common magnetic coefficient and shell decay in the critical
free state. The exponent is uniform over the words and over the
choice of the smaller smoothing power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian Cover
open Equator.Peak.Wall (terminal)
open Stress.Fixed.Construction (reportScale)
open Stress.Fixed.Construction.Mesh (Parameters)
open Ward.Blur (ShellBound)

variable {ν : Law} {k : ℕ} {α β A ξ : ℝ}

theorem shell (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0 : ℝ), ∀ {ρ : ℝ}, ρ < η → ∀ {U : ℝ → Raw} {p : RealTest}
      {i : Separate.Test} {h ξ σ t₀ : ℝ} (hn : 0 < i.n),
      0 < h → h ≤ 1 → FixedRadius ν i h → 0 < ξ → ξ < 1 → 0 < σ →
      Network ν U ξ σ → ShellBound ν U p i hn h t₀ ρ ξ σ := by
  obtain ⟨C,κ,hC,hκ,hs⟩ := Single.bound hν
  exact ready hν (zero_lt_one.trans_le hC) hκ hs


theorem mesh (hν : IsFreeBoundaryState betaChi ν) (W : Stress.Fixed.Construction.Mesh.Grid.Window) (H : Stress.Fixed.Construction.Mesh.Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hp : Parameters α β) (hA : 0 ≤ A)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hδ : ξ < 1/200 * (α/20) * β)
    (ht : TensorWindow (fun t => Change.reading (Stress.Fixed.Construction.Mesh.Grid.Net.reading W ν H k)
      (reportScale α β) A (terminal t)) ξ) :
    ∃ η > (0 : ℝ), ∀ {ρ : ℝ}, ρ < η → ∀ {p : RealTest} {i : Separate.Test}
      {h σ t₀ : ℝ} (hn : 0 < i.n),
      0 < h → h ≤ 1 → FixedRadius ν i h → 0 < σ →
      ShellBound ν (fun t => Change.reading (Stress.Fixed.Construction.Mesh.Grid.Net.reading W ν H k)
        (reportScale α β) A (terminal t)) p i hn h t₀ ρ ξ σ := by
  obtain ⟨η,hη,hs⟩ := shell hν
  refine ⟨η,hη,?_⟩
  intro ρ hρ p i h σ t₀ hn hh hu hi hσ
  exact hs hρ hn hh hu hi hξ hξ₁ hσ (network hν W H hk hp hA hξ hξ₁ hσ hδ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
