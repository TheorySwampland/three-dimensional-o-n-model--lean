module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Hard
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Equal-radius order directly at the level of the wing pressure.
Averaging the excess projection over all cuts gives the measured
deformation deficit at each radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Real MeasureTheory Set

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder UniqueCFT.Selection.WingMotion

variable {S : Finset Sweep.Site → ℝ} {M L B : ℝ}

theorem weighted_cap (hs : StripEntropy S M) (r : ℝ) (hl : L ∈ Ioc 0 (1/2:ℝ)) :
    (∫ θ in Ioc 0 L, filletWeight L θ * isolated S r L θ) =
      rootMean S r * (2*tan (L/2)-L) -
        ∫ θ in (0:ℝ)..L, filletWeight L θ * Arc.p S r L θ := by
  have hw : Continuous (filletWeight L) := by unfold filletWeight; fun_prop
  have hi : IntegrableOn (filletWeight L) (Ioc 0 L) :=
    (hw.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hj := ((Arc.integrable hs r L).continuousOn_mul hw.continuousOn isCompact_Icc).mono_set
    Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hl.1.le,← Fillet.fillet_weight_mass hl,
    ← integral_const_mul,← integral_sub (hi.const_mul _) hj]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ _
  unfold isolated Arc.p
  ring

variable (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : Fillet.UnitForce S (1/2))

include hs hf hi

theorem slope_eq (hl : L ∈ Ioc 0 (1/2:ℝ)) (t : ℝ) :
    freeSlope S L t = straightLog S t - pairLog S t - 2 * exp t * read S L t := by
  rw [freeSlope,deficit,weighted_cap hs _ hl,read,cut_total hs hf hi (exp_pos t) hl,
    straightLog,pairLog,tangentFactor,contactRate,stripGap]
  have hL := hl.1.ne'
  field_simp
  ring

theorem slope_le (hl : L ∈ Ioc 0 (1/2:ℝ)) (t : ℝ) :
    freeSlope S L t ≤ straightLog S t - pairLog S t := by
  rw [slope_eq hs hf hi hl]
  exact sub_le_self _ (mul_nonneg (mul_pos two_pos (exp_pos t)).le (read_nonneg hs hf hi hl t))

theorem ordered (hb : B ≤ 1/2) (t : ℝ) :
    AntitoneOn (fun u => freeSlope S u t) (Ioc 0 B) := by
  have hsub : Ioc 0 B ⊆ Ioc (0:ℝ) (1/2) := Ioc_subset_Ioc le_rfl hb
  intro x hx y hy hxy
  dsimp only
  rw [slope_eq hs hf hi (hsub hx),slope_eq hs hf hi (hsub hy)]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (read_mono hs hf hi t (hsub hx) (hsub hy) hxy) (mul_pos two_pos (exp_pos t)).le)

theorem diagonal (hb : B ≤ 1/2) :
    Potential.Slide.DiagonalLaw (fun t => straightLog S t - pairLog S t)
      (read S) (freeSlope S) B where
  monotone t := (read_mono hs hf hi t).mono (Ioc_subset_Ioc le_rfl hb)
  identity _ hl := .of_forall fun t => slope_eq hs hf hi ⟨hl.1,hl.2.trans hb⟩ t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
end
