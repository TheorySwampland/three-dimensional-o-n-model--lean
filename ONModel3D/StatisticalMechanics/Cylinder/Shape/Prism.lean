module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Jensen
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Match
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Definition
import Mathlib.Tactic

/-! The common external field is parametrized by t = m h L²/ρ, independent of the time aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]

def field (L : ℕ+) (ρ m t : ℝ) := ρ * t / (m * (L.val : ℝ)^2)

def logAt (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  Real.log (Z N L β r) +
    Real.log (fieldFactor β (prismMap (r * L.val) L.val) (0 : Fin N) (field L ρ m t))

def errorAt (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  radialError (fieldLaw β (prismMap (r * L.val) L.val) (0 : Fin N) (field L ρ m t)).toMeasure m

def Endpoint (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℕ+ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ L in widths,
    radialError (Periodic.law N L β (r * L.val)) m ≤ K / L.val ∧
      errorAt N L β ρ m r (t L) ≤ K / L.val

theorem card_period (L : ℕ+) (r : ℕ) [NeZero r] :
    (Fintype.card (Periodic.T (r * L.val) L) : ℝ) = (r : ℝ) * L.val ^ 3 := by
  simp only [Periodic.T, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  ring

theorem signal_eq (L : ℕ+) (ρ : ℝ) (hm : 0 < m) (r : ℕ) [NeZero r] (t : ℝ) :
    field L ρ m t * Fintype.card (Periodic.T (r * L.val) L) * m = signal L ρ r t := by
  have := width_pos L
  rw [field, card_period, signal]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
