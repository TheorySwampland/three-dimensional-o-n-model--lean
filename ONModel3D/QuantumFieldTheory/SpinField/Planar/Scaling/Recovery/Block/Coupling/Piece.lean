module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Couple a finite family of matching cells using a fixed fraction of
every left cell and at most the available mass of its right partner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling

open MeasureTheory Set
open scoped ENNReal

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {C : Set A} {D : Set B} {t : ℝ}

def piece (μ : Measure A) (ν : Measure B) (C : Set A) (D : Set B) (t : ℝ) :
    Measure (A × B) :=
  ENNReal.ofReal (t / ν.real D) • (μ.restrict C).prod (ν.restrict D)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem piece_fst (ht : 0 ≤ t) (h : t * μ.real C ≤ ν.real D) :
    (piece μ ν C D t).fst = ENNReal.ofReal t • μ.restrict C := by
  rw [piece,Measure.fst,Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,Measure.restrict_apply_univ,smul_smul]
  by_cases hz : ν.real D = 0
  · rw [hz,div_zero,ENNReal.ofReal_zero,zero_mul,zero_smul]
    rcases mul_eq_zero.mp (le_antisymm (h.trans_eq hz) (mul_nonneg ht measureReal_nonneg))
      with rfl|hu
    · simp
    rw [Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hu),smul_zero]
  rw [← ofReal_measureReal (μ := ν) (s := D),← ENNReal.ofReal_mul
    (div_nonneg ht measureReal_nonneg),div_mul_cancel₀ _ hz]

theorem piece_snd (ht : 0 ≤ t) (h : t * μ.real C ≤ ν.real D) :
    (piece μ ν C D t).snd ≤ ν.restrict D := by
  rw [piece,Measure.snd,Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_snd_prod,Measure.restrict_apply_univ,smul_smul]
  have hl : t / ν.real D * μ.real C ≤ 1 := by
    rw [div_mul_eq_mul_div]
    by_cases hz : ν.real D = 0
    · simp [hz]
    exact (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).mpr h
  have he := ENNReal.ofReal_le_ofReal hl
  rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (div_nonneg ht measureReal_nonneg),
    ofReal_measureReal] at he
  intro S
  rw [smul_apply,smul_eq_mul]
  exact (mul_le_mul_left he _).trans_eq (one_mul _)

theorem piece_support {S : Set (A × B)} (hs : MeasurableSet S)
    (hd : Disjoint S (C ×ˢ D)) (t : ℝ) : piece μ ν C D t S = 0 := by
  rw [piece,smul_apply,Measure.prod_restrict,Measure.restrict_apply hs,
    Set.disjoint_iff_inter_eq_empty.mp hd,measure_empty,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling
end
