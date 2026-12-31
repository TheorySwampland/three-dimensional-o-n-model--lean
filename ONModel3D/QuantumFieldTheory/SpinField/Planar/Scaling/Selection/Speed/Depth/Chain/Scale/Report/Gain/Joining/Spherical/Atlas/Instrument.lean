module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Room
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The bounded observations are fixed before solving for the
background. A common small radius pays for all grid weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
variable {s : Resolution} {I : Type} [Fintype I] {Q : FieldLaw 2}

structure Instrument (s : Resolution) (I : Type) [Fintype I] where
  B : ℝ
  nonneg : 0 ≤ B
  grid : ∀ m, Grid (s.count m) I
  uniform : ∀ m, (grid m).B = B
  localize : ∀ m i j, Measurable[info (s.cap m i)] ((grid m).read i j)
  moves : ∀ m i j ω, (grid m).read i j (mirrorField ω) = (grid m).read (s.pair m i) j ω

namespace Instrument

variable (d : Instrument s I)

def budget := 1 / (2 * max 1 d.B * max 1 (Fintype.card I : ℝ))

theorem budget_pos : 0 < d.budget := by unfold budget; positivity

theorem small (m : ℕ) {a : I → ℝ} (h : ∀ j, |a j| ≤ d.budget) :
    (d.grid m).size a ≤ 1/2 := by
  have he := (d.grid m).size_bound (by rw [d.uniform]; exact d.nonneg) h
  rw [d.uniform] at he
  refine he.trans ?_
  have hp := d.budget_pos
  have hb := d.nonneg
  calc
    _ ≤ max 1 (Fintype.card I : ℝ) * (max 1 d.B * d.budget) :=
      mul_le_mul (le_max_right _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
        (by positivity) (by positivity)
    _ = 1/2 := by unfold budget; field_simp

end Instrument

structure Device (s : Resolution) (I : Type) [Fintype I] extends Instrument s I where
  a : ∀ m, Fin (s.count m) → I → ℝ
  weight : ∀ m i, a m (s.pair m i) = a m i
  bound : ∀ m i j, |a m i j| ≤ toInstrument.budget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
