module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Probe
import Mathlib.Tactic.Linarith

/-! The price of appending one unit magnetic leg is bounded
uniformly on a compact set of possible probe positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open Network Network.Flow Network.Volume Finset Critical MeasureTheory
open Slot (allowance extent extra)
open QFTInfra.Foundation (Point radius)

variable {κ : Type} (F : Network.Flow.Frame κ) (η : Wide) (i : Fin 2)

def single (i : Fin 2) (y : Point 2) : Family := leaf ((y,Frame.unit.2),i)

theorem measurable_single : Measurable (single i) :=
  measurable_leaf.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)

theorem single_remote {y : Point 2} (hy : 1 + F.protect < ‖y‖) :
    Mark.Book.Remote F (single i y) := by
  refine ⟨fun p q hpq => (hpq (Subsingleton.elim (α := Fin 1) p q)).elim,
    fun _ => Slot.tuned_of_power F (p := 0) (zpow_zero _).symm,fun _ => Or.inl ?_⟩
  change 1 + F.protect * 1 < radius y
  rw [mul_one]
  exact hy.trans_le (Current.Multiple.norm_le_radius _)

theorem single_extent (y : Point 2) : extent F (single i y) = 2 + 1 + radius y := by
  have hb : breadth F.ratio.val (single i y).2 = 1 := by
    refine le_antisymm (breadth_le zero_le_one (fun _ => le_rfl) (fun _ _ => ?_))
      (last_le_breadth F.ratio.val (single i y).2 (0 : Fin 1))
    change radius (y-y) ≤ 1
    rw [sub_self,Mobius.Table.radius_zero]
    exact zero_le_one
  rw [extent,hb]
  change 2 + 1 + ∑ _ : Fin 1, radius y = _
  rw [Fin.sum_univ_one]

theorem single_gaps (y : Point 2) :
    gaps (single i y).2 (extent F (single i y)) =
      unitVolume * Real.log (extent F (single i y) / 1) := by
  let D := extent F (single i y)
  have hd : 1 ≤ D := one_le_two.trans (Slot.extent_ge F _).1
  rw [← omega_single y one_pos hd]
  change Network.Volume.omega (fun _ : Fin 1 => y) (fun _ => 1) D = Network.Volume.omega (fun _ : Unit => y) (fun _ => 1) D
  refine le_antisymm ?_ ?_
  · exact omega_dom (z := fun _ : Fin 1 => y) (s := fun _ => 1) (z' := fun _ : Unit => y) (s' := fun _ => 1) (fun _ => ⟨(),rfl,le_rfl⟩) (fun _ => one_pos) (fun _ => one_pos) D
  exact omega_dom (z := fun _ : Unit => y) (s := fun _ => 1) (z' := fun _ : Fin 1 => y) (s' := fun _ => 1) (fun _ => ⟨(0 : Fin 1),rfl,le_rfl⟩) (fun _ => one_pos) (fun _ => one_pos) D

theorem continuous_allowance : Continuous (fun y => allowance F η (single i y)) := by
  let E := fun y => extent F (single i y)
  have he : Continuous E := by
    simp only [E,single_extent]
    exact continuous_const.add OrderedPhase.Flat.continuous_radius
  have hp (y) : 0 < E y := zero_lt_two.trans_le (Slot.extent_ge F _).1
  have hl (a : ℝ) (ha : 0 < a) : Continuous (fun y => Real.log (E y / a)) :=
    (he.div_const a).log (fun y => (div_pos (hp y) ha).ne')
  have hct (y) : count (single i y).2 = 0 := by
    change (∑ _ : Fin 1, (0 : ℕ)) = 0
    exact Finset.sum_const_zero
  have hc : Continuous (fun y => extra F (single i y)) := by
    simp only [extra,single_gaps,hct]
    change Continuous (fun y => ((↑(1:ℕ):ℝ) + (↑(0:ℕ):ℝ)) + gapRate F.ratio.val *
      (unitVolume * Real.log (E y / 1) + 8*unitVolume * Real.log (E y / 2)))
    exact continuous_const.add (continuous_const.mul ((continuous_const.mul
      (hl 1 one_pos)).add (continuous_const.mul (hl 2 zero_lt_two))))
  change Continuous (fun y => F.cost^1 * markPrice F.ratio.val^(count (single i y).2) * Real.exp (η.val * extra F (single i y)))
  simp only [hct]
  exact continuous_const.mul (continuous_const.mul hc).rexp

theorem cost {ψ : RealTest} (hψ : HasCompactSupport ⇑ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ tsupport ⇑ψ, allowance F η (single i y) ≤ C := by
  obtain ⟨C,hC⟩ := hψ.exists_bound_of_continuousOn (continuous_allowance F η i).continuousOn
  refine ⟨max 0 C,le_max_left ..,fun y hy => ?_⟩
  exact (le_abs_self _).trans ((hC y hy).trans (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
