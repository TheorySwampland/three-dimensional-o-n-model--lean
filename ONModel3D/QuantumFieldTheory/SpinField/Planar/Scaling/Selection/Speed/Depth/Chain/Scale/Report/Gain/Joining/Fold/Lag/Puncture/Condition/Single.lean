module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Test
import Mathlib.Tactic.Ring

/-! For an insertion on the outer side, the variation is negligible. In either position the main response and that single variation together recover the original interior mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

open Real

variable {A ι : Type} [Fintype A] [Nonempty A] [Fintype ι] [DecidableEq ι]
    {Y : ι → Type} [∀ i, Fintype (Y i)] {S : Finset Site}
    {Q : Model (↥S → A)} {T : ∀ i, Kernel (↥S → A) (Y i)}
    {M : ι → (↥S → A) → Direction} {Z : (↥S → A) → Direction}
    {k : ℕ} {R : ℝ}

structure Controls (Q : Model (↥S → A)) (T : ∀ i, Kernel (↥S → A) (Y i))
    (M : ι → (↥S → A) → Direction) (Z : (↥S → A) → Direction)
    (k : ℕ) (R : ℝ) : Prop where
  mark : ∀ i, Strong Q k R (M i)
  rest : ∀ i, Strong Q k R (others Q T M i)
  insert : Strong Q k R Z

variable (h : Controls Q T M Z k R)
    {i : ι} {W D : Set Site}
    (ht : Test Q (T i) W D k R)
    (hm : Local W (M i)) (ho : Local D (others Q T M i))
include h ht hm

theorem Controls.remove (hz : Local D Z) : testNorm k 1 (term Q T M Z i) ≤ R⁻¹ :=
  ht.remove hm hz (h.mark i) h.insert (h.rest i)

include ho

theorem Controls.plain :
    testNorm k 1 (Q.law (∏ b, predicted Q T M b) - Q.law (others Q T M i * M i)) ≤ R⁻¹ := by
  rw [← prod_erase_mul _ (predicted Q T M) (mem_univ i)]
  exact ht.plain hm ho (h.mark i) (h.rest i)

theorem Controls.restore (hz : Local W Z ∨ Local D Z) :
    testNorm k 1 (leading Q T M Z + term Q T M Z i -
      Q.law (others Q T M i * (M i*Z))) ≤ R⁻¹ + R⁻¹ := by
  rcases hz with hi|he
  · rw [leading_eq Q T M Z i]
    exact ht.restore hm hi ho (h.mark i) h.insert (h.rest i)
  rw [add_sub_right_comm,charged_plain]
  refine (map_add_le_add ..).trans (add_le_add ?_ (h.remove ht hm he))
  rw [map_neg_eq_map]
  exact ht.apply hm (functions_mul ho he) ((h.mark i).moderate ht.one)
    ((h.rest i).mul h.insert) (.inl rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
