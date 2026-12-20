module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ComplexVariance
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactTile

/-! Sum the maximal-correlation estimate for readings in enlarged
neighbouring tiles. The separation is measured in tile units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped ComplexConjugate

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {m : ℕ} {B : ℝ} {F G : SpinConfiguration N → ℂ}

theorem cross_contact_le (hr : IsReflectionPositiveState ν.toMeasure) (hm : 0 < m)
    (hf : Continuous F) (hg : Continuous G) (hu : meanSquare ν F ≤ B) (hv : meanSquare ν G ≤ B)
    {u v : Site} (hu' : DependsOn F (Metric.closedBall (m • u) ((2*m:ℕ):ℝ)))
    (hv' : DependsOn G (Metric.closedBall (m • v) ((2*m:ℕ):ℝ))) :
    ‖cross ν F G‖ ≤ 7200 * B * contactWeight (u-v) := by
  have hB := (meanSquare_nonneg _ _).trans hu
  have hle : Real.sqrt (meanSquare ν F * meanSquare ν G) ≤ B :=
    (Real.sqrt_le_sqrt (mul_le_mul hu hv (meanSquare_nonneg _ _) hB)).trans_eq
      (Real.sqrt_mul_self hB)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [contactWeight,← div_eq_mul_inv]
  by_cases hd : 12 ≤ ‖u-v‖
  · have hsep : 4 * (1 + ((2*m:ℕ):ℝ)) ≤ dist (m • u) (m • v) := by
      rw [contactTile_dist hm,Nat.cast_mul,Nat.cast_ofNat]
      nlinarith only [hm',mul_le_mul_of_nonneg_left hd hp.le]
    have h := cross_le_of_separated hr hf hg hu' hv' hsep
    rw [contactTile_dist hm,Nat.cast_mul,Nat.cast_ofNat] at h
    have hd' : 0 < ‖u-v‖ := by linarith
    refine h.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_)
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : 4 * (300 * (1 + 2 * (m:ℝ))) * (1 + ‖u-v‖) ≤ 7200 * ((m:ℝ) * ‖u-v‖) := by
      nlinarith only [mul_le_mul_of_nonneg_right hm' (norm_nonneg (u-v)),hm',hd,
        mul_le_mul_of_nonneg_left hd hp.le]
    linarith only [mul_le_mul_of_nonneg_right hb hB]
  · refine (cross_le ν hf hg).trans ((mul_le_mul_of_nonneg_left hle (by norm_num)).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hB,mul_le_mul_of_nonneg_left (not_le.mp hd).le hB]

theorem readVariance_tiles (hr : IsReflectionPositiveState ν.toMeasure) (hm : 0 < m)
    (r : ℕ) (U : Site → SpinConfiguration N → ℂ) (hu : ∀ u, Continuous (U u))
    (hv : ∀ u, meanSquare ν (U u) ≤ B)
    (hd : ∀ u, DependsOn (U u) (Metric.closedBall (m • u) ((2*m:ℕ):ℝ))) :
    readVariance ν (fun σ => ∑ u ∈ box r, U u σ) ≤
      7200 * B * (26 * (2*r+1:ℝ)^5) := by
  have hB := (meanSquare_nonneg _ _).trans (hv 0)
  refine (readVariance_sum_le ν (box r) U hu).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (contactWeight_sum r) (by positivity : 0 ≤ 7200 * B)))
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    cross_contact_le hr hm (hu u) (G := fun σ => conj (U v σ)) (hu v).star (hv u) ?_ (hd u) ?_
  · simpa only [meanSquare,Complex.norm_conj] using hv v
  · exact fun _ _ h => congrArg (conj : ℂ → ℂ) (hd v h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
