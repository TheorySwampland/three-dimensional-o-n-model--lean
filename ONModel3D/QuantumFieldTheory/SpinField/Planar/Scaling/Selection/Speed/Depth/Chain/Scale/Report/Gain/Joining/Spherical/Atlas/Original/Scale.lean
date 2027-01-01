module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Stack

/-! The temporary shortening preserves the magnetic word up
to exactly the scalar fee recorded by the guard. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original
open Slot (Local)
variable {κ : Type} {F : Frame κ} {u τ : ℝ}
    {s : Resolution} {m : ℕ} {i : Fin (s.count m)}



def original (s : Resolution) (m : ℕ) (i : Fin (s.count m)) (w : Family) : Family :=
  ⟨w.1,fun j => .inl (s.post m i (w.2 j).pin)⟩

namespace Guard

variable (g : Guard s m i τ F.protect)

theorem erase_transfer (w : Family) :
    eraseUnits (original s m i w) = eraseUnits (g.transfer w) := by
  refine congrArg (Sigma.mk w.1) ?_
  funext j
  change Sum.inl ((s.post m i (w.2 j).pin).1,Column.windowRadius,(0:Fin 2)) =
    Sum.inl ((g.leg (w.2 j)).1,Column.windowRadius,(0:Fin 2))
  rw [g.centers]

theorem scale (Δ : ℝ) (x : Item) : fieldAt Δ (s.post m i x.pin) =
    ((g.factor x.first)^Δ)⁻¹ • fieldAt Δ (g.leg x) := by
  rw [fieldAt,fieldAt,smul_smul,g.centers,g.colors,g.unit_eq,
    Real.mul_rpow (g.factor_pos _).le (s.post m i x.pin).2.1.property.le,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (g.factor_pos _) _).ne']

theorem rescale (Δ : ℝ) (w : Family) :
    Mark.encode Δ (s.deck m i w) =
      g.expense Δ w • Mark.encode Δ (Mark.word ℝ (g.transfer w)) := by
  rw [Resolution.deck,map_prod,Mark.encode_word,expense]
  change _ = _ • ∏ j : Fin w.1, fieldAt Δ (g.leg (w.2 j))
  rw [← Finset.prod_smul]
  exact prod_congr rfl fun j _ => (Mark.encode_token _ _).trans (g.scale Δ (w.2 j))

end Guard
end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
