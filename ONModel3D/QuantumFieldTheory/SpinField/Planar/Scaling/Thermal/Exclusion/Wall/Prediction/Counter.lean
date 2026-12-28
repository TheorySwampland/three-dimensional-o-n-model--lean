module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Geometry

/-! At fixed order the truncated counterterm is a polynomial in the
ordinary thermal moments. Small inserted moments therefore suffice on
any bounded set of uninserted moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table
open Thermal.Dose.Forest (thermal continuous_thermal)
open Thermal.Dose.Cumulant (corrected truncate)
open NonGaussian (betaChi)

abbrev Raw (k : ℕ) := Finset (Fin k) → ℝ

def polynomial (k J : ℕ) (m : Raw k × Raw k) : ℝ :=
  ∑ S : Finset (Fin k), m.2 S *
    Partition.expo (-truncate J (Partition.loga (ι := Fin k) (K := ℝ) m.1)) Sᶜ

theorem continuous_polynomial (k J : ℕ) : Continuous (polynomial k J) := by
  refine continuous_finsetSum _ fun S _ => Continuous.mul (by fun_prop) ?_
  simp only [Partition.expo, Partition.Series.neg_apply, truncate, Partition.Series.cut,
    Partition.loga]
  refine continuous_finsetSum _ fun π _ => continuous_finsetProd _ fun A _ => ?_
  split
  · fun_prop
  · exact continuous_const

theorem small (k J : ℕ) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ τ > (0 : ℝ), ∀ a b : Raw k, (∀ S, |a S| ≤ M) → (∀ S, |b S| ≤ τ) →
      |polynomial k J (a,b)| ≤ ε := by
  let K := Metric.closedBall (0 : Raw k) M ×ˢ Metric.closedBall (0 : Raw k) 1
  have hc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous (continuous_polynomial k J).continuousOn) ε hε
  let τ := min 1 (δ/2)
  have ht : 0 < τ := lt_min zero_lt_one (half_pos hδ)
  refine ⟨τ,ht,fun a b ha hb => ?_⟩
  have hu : ‖a‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM).mpr fun S => by simpa using ha S
  have hv : ‖b‖ ≤ τ :=
    (pi_norm_le_iff_of_nonneg ht.le).mpr fun S => by simpa using hb S
  have hp : (a,b) ∈ K := by
    simp only [K, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
    exact ⟨hu,hv.trans (min_le_left _ _)⟩
  have hq : (a, (0 : Raw k)) ∈ K := by simp [K, hu]
  have he : dist (a,b) (a, (0 : Raw k)) < δ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right]
    exact max_lt hδ (hv.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)))
  have hz : polynomial k J (a,0) = 0 := by simp [polynomial]
  simpa only [hz, Real.dist_eq, sub_zero] using (hd _ hp _ hq he).le

variable {k : ℕ}

def raw (T : ℕ → ℝ) (n : ℕ) (x : Fin k → LatticeBond) (X : Probe) : Raw k := fun S =>
  ∫ σ, X σ * ∏ i ∈ S, thermal (XY.freeState betaChi) T 1 n (x i) σ ∂vacuum

theorem corrected_eq (T : ℕ → ℝ) (n J : ℕ) (x : Fin k → LatticeBond) (X : Observable) :
    (∫ σ, corrected (XY.freeState betaChi) T 1 n J x Finset.univ σ * X σ ∂vacuum) =
      polynomial k J (raw T n x 1, raw T n x X) := by
  let Y := fun i => thermal (XY.freeState betaChi) T 1 n (x i)
  let E := fun F : Probe => ∫ σ, X σ * F σ ∂vacuum
  have hi (S : Finset (Fin k)) : Integrable (fun σ => X σ * ∏ i ∈ S, Y i σ) vacuum :=
    (X.continuous.mul (continuous_finsetProd S fun _ _ => continuous_thermal ..)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hl : Partition.Linear E Y := by
    simpa only [div_one] using Partition.linear_integral (f := Y) hi 1
  let c := Thermal.Dose.Cumulant.block (XY.freeState betaChi) T 1 n x
  have hv : (raw T n x 1 : Raw k) = fun S =>
      Partition.moment (Thermal.Dose.Cumulant.mean (XY.freeState betaChi)) Y S := by
    funext S
    simp only [raw, Pi.one_apply, one_mul, Partition.moment, Thermal.Dose.Cumulant.mean, Y, vacuum]
  rw [polynomial, hv]
  simp_rw [mul_comm (corrected _ _ _ _ _ _ _ _)]
  refine (Partition.mean_wick hl (truncate J c) Finset.univ).trans ?_
  rw [Partition.Series.mul_apply, Finset.powerset_univ]
  simp only [← Finset.compl_eq_univ_sdiff]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
