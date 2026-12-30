module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Section
import Mathlib.Tactic.Abel

/-! The invariant sections give a trichotomy for the block step,
including the two-sided jump identity at a source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Meet.Green Meet.Resolvent Real

variable {H X U : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {Q : H →L[ℝ] U} {A : U →L[ℝ] U} {t : ℝ}
    {I : X →L[ℝ] H} {J : U →L[ℝ] H}

def Lifts.rest (b : Lifts P Q I J) : H →L[ℝ] high P Q :=
  (ContinuousLinearMap.id ℝ H - J.comp Q - I.comp P).codRestrict _ fun z => by
    change z - J (Q z) - I (P z) ∈ high P Q
    rw [mem_high,map_sub,map_sub,map_sub,map_sub,b.upper,b.lower,b.central,b.expanding]
    simp

theorem Lifts.restore (b : Lifts P Q I J) (z : H) :
    (b.rest z).val + J (Q z) + I (P z) = z := by
  change z - J (Q z) - I (P z) + J (Q z) + I (P z) = z
  abel

theorem Bands.exponent (h : Bands T P Q A t) :
    ∃ ρ > (0 : ℝ), ‖h.step‖ ≤ exp (-ρ) ∧ ‖A‖ ≤ exp (-ρ) := by
  obtain ⟨r,hr,hs⟩ := exists_between (max_lt h.step_small h.back)
  obtain ⟨hd,ha⟩ := max_lt_iff.mp hr
  have hp := (norm_nonneg A).trans_lt ha
  refine ⟨-log r,neg_pos.mpr (Real.log_neg hp hs),?_⟩
  rw [neg_neg,Real.exp_log hp]
  exact ⟨hd.le,ha.le⟩

theorem Bands.mode [CompleteSpace H] (h : Bands T P Q A t) (b : Lifts P Q I J) :
    ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∃ M : Mode T (ContinuousLinearMap.id ℝ H) P ρ K, Right M := by
  obtain ⟨B,C,hb,hB,hC⟩ := h.sections b
  obtain ⟨ρ,hρ,hs,hu⟩ := h.exponent
  let K := max (max (‖(high P Q).subtypeL‖ * ‖hb.rest‖) (‖C‖ * ‖A.comp Q‖))
    (max ‖B.comp P‖ ‖B‖)
  have hK : ‖B‖ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hstep (u : U) (z : H) (hz : Q (T z) = u) : T (C (Q z)) = C u := by
    rw [← hz]
    exact (congrArg (fun x => T (C x)) (h.reverse z).symm).trans (hC _)
  let d : Trichotomy (high P Q) U T (ContinuousLinearMap.id ℝ H) P ρ K :=
    { inject := (high P Q).subtypeL
      reverse := C
      past := hb.rest
      future := A.comp Q
      forward := h.step
      backward := A
      neutral := B.comp P
      anchor := B
      split := fun z => by
        change (hb.rest z).val + C (A (Q (T z))) + B (P z) = z
        rw [h.reverse]
        exact hb.restore z
      propagate := fun z => by
        refine Subtype.ext ?_
        change T (z - C (Q z) - B (P z)) = T z - C (Q (T z)) - B (P (T z))
        rw [map_sub,map_sub,hstep _ z rfl,hB,h.center]
      return_step := fun z => congrArg A (h.reverse z)
      right := fun _ => rfl
      left := fun z => congrArg B (h.center z)
      stable := hs
      unstable := hu
      past_bound := (le_max_left _ _).trans (le_max_left _ _)
      future_bound := (le_max_right _ _).trans (le_max_left _ _)
      neutral_bound := (le_max_left _ _).trans (le_max_right _ _)
      anchor_bound := hK }
  refine ⟨ρ,hρ,K,(norm_nonneg _).trans hK,d.mode,SplitRight.modes ?_⟩
  refine ⟨hb.central,fun x => (hB x).symm,fun _ => rfl,hC,fun z => ?_⟩
  change (hb.rest z).val + T (C (A (Q z))) + B (P z) = z
  rw [hC]
  exact hb.restore z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
