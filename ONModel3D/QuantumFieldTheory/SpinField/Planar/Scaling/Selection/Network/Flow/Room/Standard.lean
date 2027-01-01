module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Hull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Couple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pair fixing the magnetic response is legal, tuned and enclosed in its prescribed hull. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

private theorem leg_one : radius ((Pi.single 0 1 : Point 2) - 0) = 1 := by
  simp [radius,Pi.single_apply]

theorem Margins.standard (h : Margins F N) (hf : Fit F) :
    Housed F N (Motor.standard F N).1 (Motor.standard F N).2 := by
  let a := F.finer N.apart
  have hp := (of_fit hf).pos
  have ha : F.protect * a.val < 1/4 := by
    change F.protect * (F.period^N.apart)⁻¹ < _
    rw [← div_eq_mul_inv,div_lt_iff₀ (pow_pos F.period_pos _)]
    linarith only [h.pair,hp]
  have hh : Proper F (Frame.couple a a) := by
    refine ⟨Frame.couple_legal (by linarith only [ha]),?_⟩
    obtain ⟨p,hp⟩ := finer_power F N.apart
    change ∀ i : Fin 2, F.period^F.octave ((Frame.couple a a).2 i).first =
      ((Frame.couple a a).2 i).first
    intro i
    fin_cases i <;> exact Slot.tuned_of_power F hp
  have he : (Motor.standard F N).2 = Motor.hull F N Frame.unit :=
    Prod.ext rfl (Subtype.ext (mul_one _).symm)
  rw [he]
  refine h.hull hf hh (unit_power F) ?_ ?_
  · change ∀ i : Fin 2, radius (((Frame.couple a a).2 i).center-0) +
      F.protect*((Frame.couple a a).2 i).last F.ratio.val < 5*(1:ℝ)
    intro i
    fin_cases i
    · change radius ((0:Point 2)-0) + F.protect*a.val < _
      rw [radial_zero]
      linarith only [ha]
    change radius ((Pi.single 0 1 : Point 2)-0) + F.protect*a.val < _
    rw [leg_one]
    linarith only [ha]
  intro _
  have h₁ := distance_le_breadth F.ratio.val (Frame.couple a a).2
    (1:Fin 2) (0:Fin 2)
  change radius ((Pi.single 0 1 : Point 2) - 0) ≤ _ at h₁
  rw [leg_one] at h₁
  exact (one_mul _).le.trans (hf.unit_le.trans h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
