module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plateau

/-!
# Choice of a single stationary report design

For a fixed spin law the spacing of the private height coefficients
is chosen before the eventual lower bound on the subcell count.
Both the ordinary and the two-probe experiments use that design.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior


variable {ν : Grid.Law}

theorem uniform_from_local (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist)
    (h : ∀ ξ : ℝ, 0 < ξ → ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
        LocalEstimate ν k (Grid.Window.standard k hk) D m ξ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
      ∃ a P : ℝ, 0 < a ∧ 1 ≤ P ∧ Uniform ν (Grid.Window.standard k hk) k D a P ∧
        Nets.SectorBound ν (Grid.Window.standard k hk) k D a P 3 := by
  obtain ⟨ξ,hξ,hc⟩ := uniform hν ht
  obtain ⟨m,D,hm,hD,hd,hk⟩ := h ξ hξ
  refine ⟨D,hD,?_⟩
  filter_upwards [hk] with k h₁
  exact fun he => hc hD hd (by linarith only [hm]) (h₁ he)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
