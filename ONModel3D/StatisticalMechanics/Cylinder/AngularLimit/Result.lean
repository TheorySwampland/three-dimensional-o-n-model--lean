module

public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Deficit
public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Decay
import Mathlib.Tactic

/-! At large aspect ratio the measured affinity differs from the limiting zero mode by an exponentially small amount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

/-- The bound is uniform over the convergent subsequences, rotations, and translations used
to evaluate the limiting affinity. -/
theorem deficit_decay (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ}, 0 < R →
      ∀ {α : Type*} {l : Filter α} [l.NeBot] {u H η : ℝ}
        {L : α → ℕ+} {g : α → GroupO N} {y : ∀ i, Square (L i)},
      Tendsto L l Shape.widths →
      Tendsto (fun i => Real.sqrt (L i).val * dist (column (g i)) (north N)) l (𝓝 u) →
      Tendsto (fun i => Affinity.I β R (g i) (y i)) l (𝓝 η) →
      H ≤ Real.exp (-ρ * u^2 / (2 * R)) →
      H - η ≤ C * Real.exp (-Real.pi * R) := by
  obtain ⟨C, hC, hd⟩ := decay N
  refine ⟨C, hC, ?_⟩
  intro R hR α l _ u H η L g y hL hg hη hH
  exact (deficit hN hβ hρ hμ hi hA hR hL hg hη hH).trans (hd R hR)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
