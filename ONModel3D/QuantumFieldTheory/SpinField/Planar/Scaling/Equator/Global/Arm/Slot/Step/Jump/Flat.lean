module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Envelope.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Straight bands suffice for the arm estimates

The two straight aspect ratios add up to nineteen times the
original one. The larger half length is five quarters of the
original half length, so history up to eight fifths of each
straight half length suffices for the arm recursion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

theorem reading (hs : Submodular S) (he : ExteriorMonotone S) (h : Test F)
    (hd : 3*D ≤ F.R)
    (hu : ∀ E : Frame, 0 < E.R → 0 < E.e → E.e ≤ 5*E.R/2 → D ≤ E.R →
      E.R ≤ 5*F.R/4 → E.flatReading S ≤ C*(E.e/E.R)) :
    F.reading S ≤ 19*C*(F.e/F.R) := by
  obtain ⟨c,hc,hg⟩ := h.graph
  have hr := h.width
  have ht := h.thin
  have hp := h.positive
  have h₁ := hu (broad F) (by change 0 < 5*F.R/4; positivity)
    (by change 0 < 5*F.e; positivity)
    (by change 5*F.e ≤ 5*(5*F.R/4)/2; linarith only [hr,ht])
    (by change D ≤ 5*F.R/4; linarith only [hd,hr]) le_rfl
  have h₂ := hu (relay F c) (by change 0 < F.R/3; positivity)
    (by change 0 < 5*F.e; positivity)
    (by change 5*F.e ≤ 5*(F.R/3)/2; linarith only [hr,ht])
    (by change D ≤ F.R/3; linarith only [hd])
    (by change F.R/3 ≤ 5*F.R/4; linarith only [hr])
  refine (pair hs he h hc hg).trans ((add_le_add h₁ h₂).trans_eq ?_)
  change C*(5*F.e/(5*F.R/4)) + C*(5*F.e/(F.R/3)) = _
  field_simp
  ring

theorem Bound.jump (hu : Bound S C D) (hs : Submodular S) (he : ExteriorMonotone S) :
    Jump.Bound S (19*C) (3*D) :=
  fun _ h hd => reading hs he h hd fun E hr hp ht hD _ => hu E hr hp ht hD

theorem local_of_straight (hs : Submodular S) (he : ExteriorMonotone S)
    (hu : ∀ (E : Frame) (B : ℝ), 0 < E.R → 0 < E.e → E.e ≤ 5*E.R/2 → D ≤ E.R →
      0 ≤ B → Envelope.Within S (8*E.R/5) B →
      E.flatReading S ≤ C*(1+B)*(E.e/E.R)) :
    Envelope.Local S (19*C) (3*D) := by
  intro L _ B hb hw F h hd hl
  rw [mul_assoc 19 C]
  apply reading hs he h hd
  intro E hr hp ht hD hR
  exact hu E B hr hp ht hD hb fun r h' =>
    hw r ⟨h'.1,by linarith only [h'.2,hR,hl]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat
end
