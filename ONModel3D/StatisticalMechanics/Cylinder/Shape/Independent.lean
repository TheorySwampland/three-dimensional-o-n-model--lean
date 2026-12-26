module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Layer
import Mathlib.Tactic

/-! An independent pair is unlikely to have a large first average and a small displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law pair)

variable {a J t ε : ℝ} {m : ℕ}

theorem independent (N : ℕ+) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ+) (β t : ℝ), 0 < t →
      ((law N L β).prod (law N L β)).real (close N L ε t) ≤ A * t^(N.val-1) := by
  obtain ⟨A,hA,hcap⟩ := Direction.cap N hε
  refine ⟨A,hA,?_⟩
  intro L β t ht
  let μ := law N L β
  have hb : (μ.prod μ) (close N L ε t) ≤ ENNReal.ofReal (A * t^(N.val-1)) := by
    rw [Measure.prod_apply_symm (measurable_close N L ε t)]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (A * t^(N.val-1))) ?_).trans_eq ?_
    · intro y
      change μ ((fun x => (x,y)) ⁻¹' close N L ε t) ≤ _
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal
        (hcap μ (Stationary.turn_preserving L β) (layerMean y) t ht)
    rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
