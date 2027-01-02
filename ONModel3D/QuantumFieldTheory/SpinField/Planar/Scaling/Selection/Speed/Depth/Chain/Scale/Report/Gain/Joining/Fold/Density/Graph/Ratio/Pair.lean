module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Both gauge readings use the same two locations and the same second unit. Their breadth is exactly one, so the normalization of the diagram adds no time shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Network.Flow Finset
open Network.Flow.Mark (Book Leg)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready Allowed scene)
open Contact (Words)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone}
    {v : Flow.Family} {a d : Spacing} {s j k n m : ℕ} {ε : ℝ}

def first (F : Frame κ) (m : ℕ) (i : Fin 2) :=
  if i = 0 then F.ends.unit else F.finer m * F.ends.unit

theorem first_le (F : Frame κ) (m : ℕ) (i : Fin 2) : (first F m i).val ≤ F.ends.unit.val := by
  rw [first]
  split
  · exact le_rfl
  exact mul_le_of_le_one_left F.ends.unit.property.le (F.finer_le _)

theorem breadth_eq (ha : a.val ≤ 1) (hd : d.val ≤ 1) (B : ℝ) :
    breadth B (Frame.couple a d).2 = 1 := by
  have h₁ : radius ((Pi.single 0 1 : Point 2) - 0) = 1 := by
    simp [radius,Pi.single_apply]
  have h₂ : radius (0 - (Pi.single 0 1 : Point 2)) = 1 := (radius_flip _ _).trans h₁
  refine le_antisymm (breadth_le zero_le_one ?_ ?_) ?_
  · intro i
    fin_cases i
    · exact ha
    exact hd
  · intro i l
    fin_cases i <;> fin_cases l
    · rw [sub_self,Mobius.Table.radius_zero]
      exact zero_le_one
    · exact h₂.le
    · exact h₁.le
    rw [sub_self,Mobius.Table.radius_zero]
    exact zero_le_one
  exact h₁.symm.trans_le (distance_le_breadth B (Frame.couple a d).2 (1:Fin 2) (0:Fin 2))

theorem initial (h : Fit F) (m : ℕ) (i : Fin 2) :
    period F.ratio.val F.period (F.gaugePair m i) = 0 := by
  change period _ _ (Frame.couple (first F m i) F.ends.unit) = _
  rw [period,breadth_eq ((first_le F m i).trans h.unit_le) h.unit_le,Real.logb_one,Int.floor_zero]

theorem legal (h : Fit F) (m : ℕ) (i : Fin 2) :
    Legal F.protect F.ratio.val (F.gaugePair m i).2 := by
  refine Frame.couple_legal (a := first F m i) (b := F.ends.unit) ?_
  linarith only [h.tiny,mul_le_mul_of_nonneg_left (first_le F m i) h.pos.le]

theorem tuned (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z) (m : ℕ) (i : Fin 2) :
    F.Tuned (F.gaugePair m i) := by
  obtain ⟨z,hz⟩ := hp
  have h₀ := Slot.tuned_of_power F hz
  change ∀ k : Fin 2, F.period^(F.octave ((Frame.couple (first F m i) F.ends.unit).2 k).first) =
    ((Frame.couple (first F m i) F.ends.unit).2 k).first
  intro k
  fin_cases k
  · change F.period^F.octave (first F m i).val = (first F m i).val
    rw [first]
    split
    · exact h₀
    apply Slot.tuned_of_power F (p := -(m:ℤ)+z)
    change (F.period^m)⁻¹*F.ends.unit.val = _
    rw [hz,zpow_add₀ F.period_pos.ne',zpow_neg,zpow_natCast]
  exact h₀

def tone (h : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z) (m : ℕ) (i : Fin 2) :
    F.Tone := by
  have hw : breadth F.ratio.val (F.gaugePair m i).2 = 1 :=
    breadth_eq ((first_le F m i).trans h.unit_le) h.unit_le _
  exact ⟨⟨_,legal h m i,hw.ge,hw.trans_lt F.period_gt⟩,tuned hp m i⟩

theorem belongs (h : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z) (m : ℕ) (i : Fin 2) :
    (tone h hp m i).val.val = shrink F.ratio.val F.period F.period_pos (F.gaugePair m i) :=
  (shrink_label F.period_pos F.period_gt (tone h hp m i).val).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
