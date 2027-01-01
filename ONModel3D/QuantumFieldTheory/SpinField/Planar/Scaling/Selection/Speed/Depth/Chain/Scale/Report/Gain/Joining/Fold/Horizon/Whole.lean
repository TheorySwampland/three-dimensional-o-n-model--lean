module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Whole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read every density moment on the enlarged panel without changing
the retained row or the selected cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon

open Filter Asymptotics Real
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Integrability (cap shorten)
open scoped Topology Classical

variable {w J a : ℕ → ℝ} {R S : ℕ → ℕ} {g l : Filter ℕ}
    {H B P : ℕ} {C c : ℝ}

open Shift.Scale (Bounded Rapid panel radius)

open Reference MeasureTheory Meet.Reading

namespace Wide

variable {A X : Type} [Fintype A] [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    (h : Wide g l w J a R S)
include h

theorem outer_whole (hu : Integrability.Whole l a (actual w J) q U)
    (n p H B P : ℕ) :
    ∃ δ > (0:ℝ), ∀ᶠ s in l,
      ∀ i : ℤ, (i.natAbs:ℝ) ≤ H*window a s →
        i.natAbs ≤ actual w J s → (i+1).natAbs ≤ actual w J s →
      ∀ V ⊆ box (outer a B P s), ∀ v : Fin (n+1) → X, (∀ j, ‖v j‖ ≤ 1) →
        (∑ x, entries (q s i) V x * |U i V x s (n+1) v / entries (q s i) V x|^p) ≤
          exp (δ * window a s) := by
  obtain ⟨D,hD,hd⟩ := enlarge h.active H (outer_bound h.active B P)
  obtain ⟨δ,hδ,hv⟩ := hu n p D
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h.active.large,hd,hv] with s hs hd hv i hi ht ht'
  exact hv i (hi.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (zero_le_one.trans hs)))
    ht ht' _ hd

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon
end
