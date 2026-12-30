module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Rebuild
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Product
import Mathlib.MeasureTheory.Measure.Real

/-! Freeze each public height at a representative of its finite
label. The label is still sampled with its original probability and
the Gaussian coordinates now factor conditionally on this label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split

open MeasureTheory
open Recovery.Letter (Sensor)
open Recovery.Letter.Piece (Heights Row Vector window read table continuous_table)
open Recovery.Letter.Quantize (Plan)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {q r : ℕ} {H : Type} [MeasurableSpace H]
    (P : Plan H (volume : Measure (Heights q)))

def level (h : H) : Heights q :=
  (nonempty_of_measure_ne_zero (P.positive h).ne').choose

theorem level_eq (h : H) : P.height (level P h) = h :=
  (nonempty_of_measure_ne_zero (P.positive h).ne').choose_spec

theorem level_close {R d : ℝ} (hp : P.Accurate R d) (e : Heights q) :
    dist (level P (P.height e)) e < d :=
  hp.1 _ _ (level_eq P (P.height e))

variable [Fintype H] [MeasurableSingletonClass H]

def label : Law H where
  mass h := volume.real (P.height ⁻¹' {h})
  positive h := ENNReal.toReal_pos (P.positive h).ne' (measure_ne_top _ _)
  total := by
    rw [sum_measureReal_preimage_singleton Finset.univ
      (fun h _ => P.measurable (measurableSet_singleton h))]
    simp

def freeze (r : ℕ) (m : ℝ) (u : Vector q r) (e : Heights q) : Vector q r :=
  table q r m u (level P (P.height e))

theorem freeze_measurable (r : ℕ) (m : ℝ) :
    Measurable (Function.uncurry (freeze P r m)) :=
  (continuous_table q r m).measurable.comp
    (measurable_fst.prodMk ((measurable_of_finite (level P)).comp
      (P.measurable.comp measurable_snd)))

def frozen (ν : ProbabilityMeasure Ω) (c : Site) (L r : ℕ) (m : ℝ) :
    Sensor (P.Alphabet (Row q r × Fin 2)) c L :=
  (window ν c L q r).sensor P (freeze_measurable P r m)

theorem frozen_mass (ν : ProbabilityMeasure Ω) (c : Site) (L r : ℕ) (m : ℝ)
    (i : Site) (σ : Ω) (w : P.Alphabet (Row q r × Fin 2)) :
    ((frozen P ν c L r m).read σ i).mass w =
      (label P).mass w.1 * Plan.chance w.2 (Draw.projection ν c L q r m i σ (level P w.1)) := by
  let F := freeze P r m (read ν c L q r i σ)
  have hm : Measurable F := (freeze_measurable P r m).comp measurable_prodMk_left
  change (P.partition _).mass F (w.1,w.2) = _
  rw [P.mass_eq hm]
  let C := Plan.chance w.2 (table q r m (read ν c L q r i σ) (level P w.1))
  refine Eq.trans (b := ∫ _ in P.height ⁻¹' {w.1}, C ∂volume) ?_ ?_
  · refine integral_congr_ae ((ae_restrict_mem (P.measurable (measurableSet_singleton w.1))).mono
      fun e he => ?_)
    have hh : P.height e = w.1 := he
    simp only [C,F,freeze,hh]
  · rw [setIntegral_const,smul_eq_mul]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split
end
