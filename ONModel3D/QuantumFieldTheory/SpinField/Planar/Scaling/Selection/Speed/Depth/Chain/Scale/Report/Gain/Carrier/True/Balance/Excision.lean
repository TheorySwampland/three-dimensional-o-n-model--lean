module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Coin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Discard
import Mathlib.Tactic.Ring

/-! In the conditional log mass of a fixed interior, the unused
coin cost is independent of the observed exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo mix mix_in mix_out)
open Meet.Reading (project)
open Real (log exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {F C : Type} [Fintype F] [Fintype C] {L : ℕ} {P : Sensor F 0 L} {K : F → Law C}
    {ν : ProbabilityMeasure Ω} {S W V U : Finset Site}

def part (H : Finset Site → Finset Site → ℝ) (V I S : Finset Site) :=
  H V S - H (V \ I) S

theorem page_mask (K : F → Law C) (p : Law (↥V → F)) (x : ↥V → F × C)
    {S T U : Finset Site} (h : ∀ i ∈ U, i ∈ S ↔ i ∈ T) :
    page K V p x U S = page K V p x U T := by
  unfold page restrictedMass
  refine congrArg log (congrArg p.mean (funext fun y => prod_congr rfl fun i hi => ?_))
  simp only [h i.val (mem_filter.mp hi).2]

theorem page_used {S : Finset Site} {x y : ↥V → F × C}
    (h : ∀ i : ↥V, (i.val ∈ S → (x i).1 = (y i).1) ∧ (i.val ∉ S → (x i).2 = (y i).2))
    (K : F → Law C) (p : Law (↥V → F)) (U : Finset Site) :
    page K V p x U S = page K V p y U S := by
  unfold page restrictedMass
  refine congrArg log (congrArg p.mean (funext fun u => prod_congr rfl fun i _ => ?_))
  by_cases hi : i.val ∈ S
  · simp only [Function.comp_apply,ite_eq_left hi,(h i).1 hi]
  simp only [Function.comp_apply,ite_eq_right hi,(h i).2 hi]

variable {I : Finset Site} [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C]

def mixedLaw (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    (S : Finset Site) := (reader (mix P (coarse P K) S)).draw ν

theorem part_eq (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    (hi : I ⊆ U) (hu : U ⊆ V) (x : ↥V → F × C) (S : Finset Site) :
    log (inside (mixedLaw ν P K S) U I (project hu x)) =
      part (page K V (field ν P V) x) U I S + ∑ i ∈ I, log (coin F C S i) := by
  let Q := mix P (coarse P K) S
  rw [inside,mixedLaw,← field_entries,← field_entries,
    Real.log_div ((field ν Q U).positive _).ne' ((field ν Q (U \ I)).positive _).ne',
    mixed_log ν P K hu x S]
  let ha : U \ I ⊆ U := sdiff_subset
  have he : project ha (project hu x) = project (ha.trans hu) x := rfl
  rw [he,mixed_log ν P K (ha.trans hu) x S,part,
    ← sum_sdiff hi (f := fun i => log (coin F C S i))]
  ring

theorem part_diff (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    (hi : I ⊆ W) (hw : W ⊆ U) (hu : U ⊆ V) (x : ↥V → F × C) (S : Finset Site) :
    part (page K V (field ν P V) x) U I S - part (page K V (field ν P V) x) W I S =
      log (inside (mixedLaw ν P K S) U I (project hu x)) -
        log (inside (mixedLaw ν P K S) W I (project hw (project hu x))) := by
  rw [part_eq ν P K (hi.trans hw) hu x S]
  have he : project hw (project hu x) = project (hw.trans hu) x := rfl
  rw [he,part_eq ν P K hi (hw.trans hu) x S,add_sub_add_right_eq_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
