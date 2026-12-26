module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Rows

/-! Square-sum identities on arbitrary finite position sets and the reflected Appell pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small

open Finset

open Table.Partition
open MeasureTheory

variable {B f n g W R k K : ℕ} {ε b : ℝ} {A : Layout B f}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable {β : ℝ} {p : ℤ} {S : Fin f → Finset Site} {u : Fin f → Site} {d : Fin f → ℕ}
  {H : Fin f → Site → Site → ℝ} {y : Fin f → Site}

theorem square_eq (T : (Fin f → Site) → SpinConfiguration N → ℝ) (S : Fin f → Finset Site) :
    squareNorm ν 2 S T ^ 2 = ∫ σ, ∑ y ∈ Fintype.piFinset S, T y σ ^ 2 ∂ν.toMeasure := by
  unfold squareNorm
  simp only [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem square_sum (S : Fin f → Finset Site) :
    squareNorm ν 2 S (prediction i j ν R p u d H) ^ 2 =
      ∑ y ∈ Fintype.piFinset S, ∫ σ, prediction i j ν R p u d H y σ ^ 2 ∂ν.toMeasure := by
  rw [square_eq, integral_finsetSum _ fun y _ => prediction_sq p y]

theorem paired_square (h : Threshold.BoundaryState β ν) (hu : ∀ e, ∀ x ∈ S e, p ≤ x 0)
    (hc : ∀ e, ∀ x ∈ S e, cell (u e) (d e) x ⊆ S e) :
    (∫ σ, paired i j ν R p S u d H σ ∂ν.toMeasure) =
      squareNorm ν 2 S (prediction i j ν R p u d H) ^ 2 := by
  have hi (y : Fin f → Site) (_ : y ∈ Fintype.piFinset S) :
      Integrable (fun σ => reading i j ν R u d H y σ * reading i j ν R u d H y (flip p σ)) ν.toMeasure :=
    (reading_continuous.mul (reading_continuous.comp (continuous_flip p))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [square_sum]
  refine (integral_finsetSum _ hi).trans ?_
  exact sum_congr rfl fun _ hy => pair_rows h hu hc hy

theorem paired_le (h : Threshold.BoundaryState β ν) (hu : ∀ e, ∀ x ∈ S e, p ≤ x 0)
    (hc : ∀ e, ∀ x ∈ S e, cell (u e) (d e) x ⊆ S e) {U : Fin f → Finset Site}
    (hs : ∀ e, S e ⊆ U e) :
    |∫ σ, paired i j ν R p S u d H σ ∂ν.toMeasure| ≤
      squareNorm ν 2 U (prediction i j ν R p u d H) ^ 2 := by
  rw [paired_square h hu hc, abs_of_nonneg (sq_nonneg _), square_sum, square_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => integral_nonneg fun _ => sq_nonneg _
  exact fun _ hy => Fintype.mem_piFinset.2 fun e => hs e (Fintype.mem_piFinset.1 hy e)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small
end
