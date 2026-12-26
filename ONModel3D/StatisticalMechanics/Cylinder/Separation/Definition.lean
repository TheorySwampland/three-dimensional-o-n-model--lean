module

public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Kernel
public import ONModel3D.StatisticalMechanics.Cylinder.Unitary.Result
import Mathlib.Tactic

/-! Separation of the second-layer support in oscillator.md (6).
The input measures the size of a small first-layer mean or a
large displacement under the squared opposite-layer kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Separation

open MeasureTheory Filter Direction
open Cylinder.Frame
open Restriction (H)
open Vacuum (turn orthogonal)
open scoped InnerProductSpace ComplexConjugate

def bad (N L : ℕ+) (m t : ℝ) : Set (Layer N L × Layer N L) :=
  {z | ‖layerMean z.1‖ < m ∨ t ≤ ‖layerMean z.1 - layerMean z.2‖}

def Tail (N : ℕ+) (β : ℝ) (r : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ b : ℝ, 0 < b ∧ ∃ m : ℝ, 0 < m ∧
    ∀ᶠ L in Shape.widths, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      (∫ z in bad N L m t, Affinity.U N L β r z ^ 2 ∂Facing.independent N L β) ≤
        A * Real.exp (-b * L.val * t^2)

def Decay (N : ℕ+) (β : ℝ) (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ b : ℝ, 0 < b ∧
    ∀ᶠ L in Shape.widths, ∀ (d : ℕ+) (R : Action N d), IsType R → ∀ (g : GroupO N) (y : Square L),
      ‖Unitary.test (Facing.law N L β) β R g y
        (Unitary.lift (Facing.law N L β) β (Affinity.U N L β r))
        (Unitary.lift (Facing.law N L β) β (Affinity.U N L β r))‖ ≤
        C * Real.exp (-b * L.val * dist (column g) (north N) ^ 2)

def cap (N L : ℕ+) (m D : ℝ) : Set (Layer N L × Layer N L) :=
  {z | m/2 ≤ ‖layerMean z.2‖ ∧ dist (normal z.2) (north N) < D/3}

def scale (m : ℝ) := min m 1 / 8

theorem scale_pos {m : ℝ} (hm : 0 < m) : 0 < scale m := by unfold scale; positivity

theorem measurable_bad (N L : ℕ+) (m t : ℝ) : MeasurableSet (bad N L m t) :=
  (measurableSet_lt ((continuous_mean.comp continuous_fst).norm.measurable) measurable_const).union
    (measurableSet_le measurable_const
      (((continuous_mean.comp continuous_fst).sub (continuous_mean.comp continuous_snd)).norm.measurable))

theorem measurable_cap (N L : ℕ+) (m D : ℝ) : MeasurableSet (cap N L m D) :=
  (measurableSet_le measurable_const ((continuous_mean.comp continuous_snd).norm.measurable)).inter
    (measurableSet_lt ((measurable_normal.comp measurable_snd).dist measurable_const) measurable_const)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Separation
end
