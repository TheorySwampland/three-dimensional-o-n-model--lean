module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Slot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Template entries and their inverses in a single set of bounded units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open PowerSeries Asymptotics Real

/-- A template has two stationary matrices, one from finite reports and
one from true point insertions. Their inverses and the zeroth-order
inverse at the actual base must be bounded in the same units. -/
structure Template (I : Type) where
  matrix : Matrix I I (PowerSeries ℝ)
  initial : Matrix I I ℝ
  prediction : Matrix I I ℝ
  actual : Matrix I I ℝ
  inverse : Matrix I I (PowerSeries ℝ)
  predictedInverse : Matrix I I ℝ
  actualInverse : Matrix I I ℝ

namespace Template

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℝ} {T : Template I}

/-- The matrix equations are imposed before evaluating any nonzero
displacement. -/
structure Regular (T : Template I) (K : ℝ) : Prop where
  one : 1 ≤ K
  formal : T.matrix * T.inverse = 1
  center : T.initial * (T.matrix.map (coeff 0)) = 1
  stationary : T.predictedInverse * T.prediction = 1
  field : T.actual * T.actualInverse = 1
  zero : Entries realNorm T.initial K
  finite : Entries realNorm T.predictedInverse K
  exact : Entries realNorm T.actualInverse K

def entry (T : Template I) (K : ℝ) (i j : I) : Slot where
  series := T.matrix i j
  prediction := T.prediction i j
  actual := T.actual i j
  cost := K

def slot (T : Template I) (K : ℝ) (i j : I) : Slot where
  series := T.inverse i j
  prediction := T.predictedInverse i j
  actual := T.actualInverse i j
  cost := 2*K

theorem Regular.recovery (h : Regular T K) {d : ℝ}
    (hd : Entries realNorm (T.actual - T.prediction) d) (i j : I) :
    |(T.slot K i j).actual - (T.slot K i j).prediction| ≤
      (Fintype.card I : ℝ)^2 * K^2 * d := by
  rw [abs_sub_comm]
  exact (inverse_difference h.field h.stationary h.finite h.exact hd i j).trans_eq (by ring)

theorem Regular.radius_bound (h : Regular T K) {d r : ℝ} {m : ℕ}
    (hd : Entries (radius realNorm m r)
      ((T.matrix.map (coeff 0)).map PowerSeries.C - T.matrix) d)
    (hsmall : (Fintype.card I : ℝ)^2 * K * d ≤ 1/2) :
    Entries (radius realNorm m r) T.inverse (2*K) := by
  have hzero : T.initial.map PowerSeries.C *
      (T.matrix.map (coeff 0)).map PowerSeries.C = 1 := by
    rw [← Matrix.map_mul, h.center]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hb : Entries (radius realNorm m r) (T.initial.map PowerSeries.C) K := by
    intro i j
    rw [Matrix.map_apply, radius_C]
    exact h.zero i j
  exact inverse_radius h.formal hzero hb hd hsmall

theorem Regular.accuracy (h : Regular T K) {r d : ℝ} {m : ℕ} (hr : 1 ≤ r)
    (hd : (r⁻¹) ^ (m+1) ≤ d)
    (hf : Entries (radius realNorm m r) T.matrix K)
    (hi : Entries (radius realNorm m r) T.inverse (2*K))
    (he : Entries realNorm (evaluate m T.matrix - T.prediction) d)
    (i j : I) :
    |(T.slot K i j).prediction - WordJet.read m (T.slot K i j).series| ≤
      (Fintype.card I : ℝ)^2 * (2*K)^2 * (1+K) * d := by
  have hg : Entries realNorm T.predictedInverse (2*K) := fun i j =>
    (h.finite i j).trans (by linarith only [h.one])
  exact inverse_read h.formal h.stationary hr hd hf hi hg he i j

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
