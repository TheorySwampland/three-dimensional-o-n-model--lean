module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Prediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The prediction bound on the leading coefficient

The estimate at one fixed multiple of the support radius follows
from the uniform comparison and the finite-scale antipodal bound.
It supplies the dual estimate required by the response argument.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory
open scoped Topology

/-- Comparison of the free predictions at two radii on the same observable. -/
def PredictionComparison (P : Observable → Prop) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ X, P X → DependsOn X (box r : Set Site) →
    ∀ k, r ≤ k → prediction X k ≤ D * prediction X r

private theorem factor_at_multiple {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hs : Slow w) {K : ℕ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, w n ≤ 2 * w (K * n) := by
  filter_upwards [hs K (K + 1) (by positivity) (lt_add_one _) (1 / 2) (by norm_num)] with n hn
  have h₁ : (K : ℝ) * n ≤ ((K * n : ℕ) : ℝ) := by rw [Nat.cast_mul]
  have h₂ : ((K * n : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * n := by
    rw [Nat.cast_mul, add_mul, one_mul]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hh : (1 : ℝ) / 2 ≤ w (K * n) / w n := by
    linarith only [(abs_lt.mp (hn (K * n) h₁ h₂)).1]
  linarith only [(le_div_iff₀ (hw n)).mp hh]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D : Calibration} {p : Part} {ε η : ℝ}

/-- At a sufficiently large fixed multiple of `r`, the error in the
coefficient can be bounded by a single copy of the weighted maximum.
This suffices to prove (2) uniformly on each support cube. -/
theorem HasDualBound.of_movingComparison (hcal : Calibrated ν Δ B z D)
    (hε : 0 ≤ ε) (hmeter : MeterBound ν Δ p ε)
    (hpred : PredictionComparison (Admissible p))
    (hmove : MovingComparison ν Δ B z D p ε η) :
    HasDualBound (Admissible p) (D.coefficient p) (D.factor p) := by
  apply HasDualBound.of_calibrated hcal p
  obtain ⟨_, _, hcal⟩ := hcal
  obtain ⟨hw, _, hs, _⟩ := hcal p
  obtain ⟨_, _, hmove⟩ := hmove
  obtain ⟨K₁, hK₁, hm⟩ := hmove 1 one_pos
  obtain ⟨C, hC, K₀, hd⟩ := hmeter
  obtain ⟨A, hA, ha⟩ := hpred
  let K := max K₀ K₁
  have hK : 0 < K := hK₁.trans_le (le_max_right _ _)
  refine ⟨2 * (1 + C) * K ^ 3 * A, by positivity, ?_⟩
  filter_upwards [ha, factor_at_multiple hw hs hK, eventually_ge_atTop (D.base p).val]
    with r hr hh hbase X hX hsupp
  have hr' := (D.base p).pos.trans_le hbase
  let M := ((K * r : ℕ) : ℝ) ^ 3 * (A * prediction X r)
  have hM : PredictionBound ε r (K * r) X M :=
    initial_prediction_bound hε (Nat.mul_pos hK hr') hA.le
      (fun k hk _ => hr X hX hsupp k hk)
  have h₁ := (hm r hbase (K * r) (Nat.mul_le_mul_right _ (le_max_right _ _))
    X hX hsupp M hM).1
  have h₂ := hd r hr' (K * r) (Nat.mul_le_mul_right _ (le_max_left _ _)) X hX hsupp M hM
  have h₃ : |D.coefficient p X| * D.factor p (K * r) ≤ (1 + C) * M := by
    rw [← abs_of_pos (hw (K * r)), ← abs_mul]
    have hh' := (abs_sub_abs_le_abs_sub _ _).trans h₁
    linarith only [hh', h₂]
  calc
    _ ≤ |D.coefficient p X| * (2 * D.factor p (K * r)) :=
      mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ ≤ 2 * ((1 + C) * M) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h₃ zero_le_two
    _ = _ := by
      unfold M
      rw [Nat.cast_mul]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
