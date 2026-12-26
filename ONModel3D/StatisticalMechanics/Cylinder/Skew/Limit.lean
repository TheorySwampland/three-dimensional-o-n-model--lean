module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Window
import Mathlib.Tactic

/-! The common bulk pressure may have a two-sided sublinear error. Absorb the lower error
by shifting that pressure by a quantity of order the inverse of the squared width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

variable {β P₀ c ε : ℝ}

theorem limit (hβ : 0 ≤ β)
    (h : Tendsto (fun L : ℕ+ => (Real.log (Spectral.partition N L β L.val) -
      (L.val:ℝ)^3 * P₀) / L.val) Shape.widths (𝓝 0))
    (hd : ∀ R : ℕ+, Even R.val →
      Cyclic.heat N R β R.val ≤ Spectral.partition N R β R.val ^ 2)
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in Shape.widths, ∀ p : ℕ, c * L.val ≤ p → p ≤ L.val →
      Cyclic.heat N L β p ≤ Real.exp (ε * L.val) *
        Spectral.partition N L β L.val ^ ((2 * (p : ℝ)) / L.val) := by
  let δ := ε*c^2/16
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : ∀ᶠ R : ℕ+ in Shape.widths,
      (Real.log (Spectral.partition N R β R.val) - (R.val:ℝ)^3 * P₀) / R.val ≤ δ :=
    h.eventually (ge_mem_nhds hδ)
  filter_upwards [Shape.even, choose_even hu hc, h.eventually (le_mem_nhds (neg_neg_of_pos hδ))]
    with L hl hk hx p hp hpL
  obtain ⟨R,hr,hrp,hcr,hy⟩ := hk p hp
  have hr' : (0:ℝ) < R.val := by exact_mod_cast R.pos
  obtain ⟨P', hy', hx'⟩ := lower_correction hδ hr' (by exact_mod_cast hrp.trans hpL) hx hy
  rw [show 2*δ = ε*c^2/8 by unfold δ; ring] at hy'
  exact comparison hβ hε hc hr hl hrp hpL hcr (hd R hr) hy' hx'

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
