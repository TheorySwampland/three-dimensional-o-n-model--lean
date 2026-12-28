module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Ball

/-! The narrow pair when at least one spectator lies within a fixed multiple
of its width. The gain in the volume of that spectator is larger than the
strength of the pair, uniformly in the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Stress.Geometry
open MeasureTheory Metric
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B h t q : ℝ} {v p : Point 2} {n : ℕ}

/-- The real rows are bounded by the extended chain with doubled exponents. -/
theorem endRow_chain (hΔ : 0 < Δ) (u w : Point 2) (y : Config 2 n) :
    ENNReal.ofReal (∏ i, endRow Δ u w y i) ≤
      chain (endWeight (2 * Δ) u w) (pole (2 * Δ)) y := by
  have hr (x : Point 2) : 0 ≤ radius x ^ (-(2 * Δ)) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hs (i : Fin n) : 0 ≤ ∑ j ∈ Finset.univ.filter (i < ·), radius (y i - y j) ^ (-(2 * Δ)) :=
    Finset.sum_nonneg fun _ _ => hr _
  have hp : 0 < 2 * Δ := by positivity
  unfold chain
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ =>
    zero_le_one.trans (endRow_bounds Δ u w y i).1]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [endRow, ENNReal.ofReal_add (add_nonneg (add_nonneg zero_le_one (hr _)) (hr _)) (hs i),
    ENNReal.ofReal_add (add_nonneg zero_le_one (hr _)) (hr _),
    ENNReal.ofReal_add zero_le_one (hr _), ENNReal.ofReal_one,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => hr _]
  exact add_le_add (add_le_add (add_le_add le_rfl (ofReal_le_pole hp _)) (ofReal_le_pole hp _))
    (Finset.sum_le_sum fun j _ => ofReal_le_pole hp _)

theorem endWeight_power (hq : 1 ≤ q) (b : ℝ) (u w x : Point 2) :
    endWeight b u w x ^ q ≤ (2 ^ (q - 1) * 2 ^ (q - 1)) * endWeight (q * b) u w x := by
  have h2 : (1 : ℝ≥0∞) ≤ 2 ^ (q - 1) := by
    simpa using ENNReal.rpow_le_rpow (one_le_two (α := ℝ≥0∞)) (sub_nonneg.mpr hq)
  unfold endWeight
  calc
    _ ≤ 2 ^ (q - 1) * ((1 + pole b (x - u)) ^ q + pole b (x - w) ^ q) :=
      ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
    _ ≤ 2 ^ (q - 1) * (2 ^ (q - 1) * (1 + pole (q * b) (x - u)) +
        2 ^ (q - 1) * pole (q * b) (x - w)) := by
      refine mul_le_mul_right (add_le_add ?_ ?_) _
      · refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq).trans_eq ?_
        rw [ENNReal.one_rpow, pole_rpow]
      · rw [pole_rpow]
        exact le_mul_of_one_le_left zero_le h2
    _ = _ := by ring

/-- The numerical factors in the power of the near bound. -/
def nearFactor (q : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * ((n : ℝ) + 3) ^ (n + 2)) ^ q *
    (rowFactor q n * (2 ^ (q - 1) * 2 ^ (q - 1))) ^ n

theorem nearFactor_ne_top (hq : 1 ≤ q) (n : ℕ) : nearFactor q n ≠ ⊤ := by
  have h2 : (2 : ℝ≥0∞) ^ (q - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) ENNReal.ofNat_ne_top
  exact ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hq) ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (rowFactor_ne_top hq n) (ENNReal.mul_ne_top h2 h2)))

theorem pair_chain (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (hq : 1 ≤ q)
    (l : Fin n → Fin 2) (y : Config 2 n) (hy : Function.Injective (ends h v p y)) :
    ‖pair K Δ B h v p l y‖ₑ ^ q ≤
      ENNReal.ofReal |strength Δ B h| ^ q * nearFactor q n *
        chain (endWeight (q * (2 * Δ)) (p - h • v) (p + h • v)) (pole (q * (2 * Δ))) y := by
  have hq₀ := zero_le_one.trans hq
  have h₀ : 0 ≤ 2 * ((n : ℝ) + 3) ^ (n + 2) := by positivity
  have hb := ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal (pair_near hν hS hl B l y hy)) hq₀
  rw [← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) h₀),
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hq₀,
    ENNReal.mul_rpow_of_nonneg _ _ hq₀] at hb
  refine hb.trans ?_
  have h2 : (1 : ℝ≥0∞) ≤ 2 ^ (q - 1) := by
    simpa using ENNReal.rpow_le_rpow (one_le_two (α := ℝ≥0∞)) (sub_nonneg.mpr hq)
  have hc := (ENNReal.rpow_le_rpow (endRow_chain (one_half_pos.trans hl.lower)
    (p - h • v) (p + h • v) y) hq₀).trans
    (chain_power hq (fun x => endWeight_power hq (2 * Δ) (p - h • v) (p + h • v) x)
      (fun x => by
        rw [pole_rpow]
        exact le_mul_of_one_le_left zero_le (one_le_mul h2 h2)) y)
  rw [nearFactor, mul_assoc, mul_assoc, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right hc _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
