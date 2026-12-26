module

public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Compare
import Mathlib.Tactic

/-! Only the zero-mode mass is needed for an upper bound on any limiting affinity deficit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

variable {α : Type*} {l : Filter α} [l.NeBot] {u H η : ℝ}
    {L : α → ℕ+} {g : α → GroupO N} {y : ∀ i, Square (L i)}

theorem exact_limit (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ) (hR : 0 < R)
    (hL : Tendsto L l Shape.widths)
    (hg : Tendsto (fun i => Real.sqrt (L i).val * dist (column (g i)) (north N)) l (𝓝 u))
    (hη : Tendsto (fun i => Affinity.I β R (g i) (y i)) l (𝓝 η)) :
    |η - Real.exp (-ρ * u^2 / (2 * R))| ≤ 2 * allowance N R := by
  have hm := overlap_limit hρ hR (hL.mono_right Shape.widths_le) hg
  apply le_of_forall_pos_le_add
  intro ε he
  apply le_of_tendsto ((hη.sub hm).abs)
  filter_upwards [hL.eventually (compare hN hβ hρ hμ hi hA hR he)] with i h
  exact h (g i) (y i)

theorem deficit (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ) (hR : 0 < R)
    (hL : Tendsto L l Shape.widths)
    (hg : Tendsto (fun i => Real.sqrt (L i).val * dist (column (g i)) (north N)) l (𝓝 u))
    (hη : Tendsto (fun i => Affinity.I β R (g i) (y i)) l (𝓝 η))
    (hH : H ≤ Real.exp (-ρ * u^2 / (2 * R))) : H - η ≤ 2 * allowance N R := by
  have he := exact_limit hN hβ hρ hμ hi hA hR hL hg hη
  rw [abs_sub_comm] at he
  exact (sub_le_sub hH (le_refl η)).trans ((le_abs_self _).trans he)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
