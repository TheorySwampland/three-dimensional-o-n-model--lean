module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Parameters

/-! # Expressing the ordered row through the scalar signal derivatives -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

open Posterior

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}


open Variation QFTInfra.Foundation

variable {I : Type} [Fintype I] [TopologicalSpace Ω] {x : I → Point 2}
    {S : I × Fin 2 → Ω → ℝ} {V : I → Label → Fin 2 → Ω → ℝ} {w : WindowData x S V}

def full (w : WindowData x S V) (a : Label) (u : I × Fin 2) : Ω → ℝ :=
  w.drive u.1 (probe a) u.2

open scoped Classical in
def single (w : WindowData x S V) (j : I) (b : Label) (u : I × Fin 2) : Ω → ℝ :=
  if u.1 = j then w.drive j (probe b) u.2 else 0

open scoped Classical in
def mixed (U : Acceleration w) (j : I) (a b : Label) (u : I × Fin 2) : Ω → ℝ :=
  if u.1 = j then U.change j a b u.2 else 0

omit [MeasurableSpace Ω] in
theorem full_score (w : WindowData x S V) (y : I × Fin 2 → ℝ) (a : Label) :
    totalScore S (full w a) y = ⇑(w.totalScore y (probe a)) := by
  funext ω
  rw [totalScore, Fintype.sum_prod_type, WindowData.totalScore, ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (w.localScore_apply y i (probe a) ω).symm

omit [MeasurableSpace Ω] in
theorem single_score (w : WindowData x S V) (y : I × Fin 2 → ℝ) (j : I) (b : Label) :
    totalScore S (single w j b) y = ⇑(w.localScore y j (probe b)) := by
  classical
  funext ω
  rw [totalScore, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simpa only [single, ↓reduceIte] using (w.localScore_apply y j (probe b) ω).symm
  · intro i _ hij
    simp [single, hij]
  simp

omit [MeasurableSpace Ω] in
theorem mixed_rate (U : Acceleration w) (y : I × Fin 2 → ℝ) (j : I) (a b : Label) :
    rateValue S (full w a) (single w j b) (mixed U j a b) y = ⇑(U.rate y j a b) := by
  classical
  funext ω
  rw [rateValue, Fintype.sum_prod_type, Finset.sum_eq_single j]

  · simp only [mixed, full, single, ↓reduceIte, Acceleration.rate,
      ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
      Acceleration.residual, ContinuousMap.coe_mk, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro i _ hij
    simp [mixed, single, hij]
  simp

variable [CompactSpace Ω] [OpensMeasurableSpace Ω]

theorem pair_eq (U : Acceleration w) (ν : ProbabilityMeasure Ω) (y : I × Fin 2 → ℝ)
    (j : I) (a b : Label) :
    pair ν S (full w a) (single w j b) (mixed U j a b) y =
      (U.ordered ν y).totalPair j a b := by
  rw [pair, full_score, single_score, mixed_rate, ordered_pair]

theorem triple_eq (U : Acceleration w) (ν : ProbabilityMeasure Ω) (y : I × Fin 2 → ℝ)
    (j k : I) (a b c : Label) :
    triple ν S (full w a) (single w j b) (mixed U j a b) (single w k c) (mixed U k a c) y =
      (U.ordered ν y).totalTriple j k a b c := by
  rw [triple, full_score, single_score, single_score, mixed_rate, mixed_rate, ordered_triple]

structure FitsRow (P : Row I ν) (U : Acceleration w) (j : I) (a b : Label) : Prop where
  position : table P.sensors 0 = S
  commonSpeed : table P.common 0 = full w a
  localSpeed : slope P.sensors 0 = single w j b
  change : slope P.common 0 = mixed U j a b

structure FitsColumn (P : Column I ν) (U : Acceleration w)
    (j k : I) (a b c : Label) : Prop where
  position : table P.sensors 0 = S
  commonSpeed : table P.common 0 = full w a
  inner : table P.row 0 = single w j b
  innerRate : table P.cross 0 = mixed U j a b
  outer : slope P.sensors 0 = single w k c
  outerRate : slope P.common 0 = mixed U k a c

variable {j k : I} {a b c : Label} {U : Acceleration w} {L : ℝ} {y : I × Fin 2 → ℝ}

theorem FitsRow.bound {P : Row I ν} (h : FitsRow P U j a b) (hp : P.Valid L)
    (hy : ∑ i, (y i) ^ 2 ≤ L ^ 4) :
    |(U.ordered ν y).totalPair j a b| ≤ Real.exp (-(L ^ 6)) := by
  have he := hp.estimate hy
  rw [Row.result, h.position, h.commonSpeed, h.localSpeed, h.change, pair_eq] at he
  exact he

theorem FitsColumn.bound {P : Column I ν} (h : FitsColumn P U j k a b c) (hp : P.Valid L)
    (hy : ∑ i, (y i) ^ 2 ≤ L ^ 4) :
    |(U.ordered ν y).totalTriple j k a b c| ≤ Real.exp (-(L ^ 6)) := by
  have he := hp.estimate hy
  rw [Column.result, h.position, h.commonSpeed, h.inner, h.innerRate, h.outer, h.outerRate,
    triple_eq] at he
  exact he

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
