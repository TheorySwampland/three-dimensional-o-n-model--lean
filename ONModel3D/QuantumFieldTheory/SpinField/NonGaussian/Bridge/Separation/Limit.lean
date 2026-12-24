module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage

/-! Exhaustion of a finitely weakened XY state at the fixed temperature.
The full, lower-temperature and modified couplings share one vertex set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram XY XY.Current Arm
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (beta_pos)
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β]

local notation "μ" => XY.freeState β

variable (L : Finset LatticeBond)

theorem tendsto_full {t : ℝ} (ht : 0 ≤ t) (p : Charge Site) :
    Tendsto (fun n => fourier (volume β L n).charge (fun _ => t) (relabel (projection L n) p))
      atTop (𝓝 (readCharge (freeState t) p)) := by
  have hr : Tendsto (region L) atTop atTop := tendsto_atTop.mpr (eventually_region L)
  refine ((tendsto_readCharge ht p).comp hr).congr' ?_
  filter_upwards [hr.eventually ((Dipole.local_charge p).finite ht)] with n h
  exact (h (Finset.mem_insert_self _ _)).symm

theorem tendsto_partial (p : Charge Site) :
    Tendsto (fun n => partialMoment β L n p) atTop (𝓝 (weakened β μ L p)) := by
  let f := fun n m => Current.weight (rate (-half β L)) m *
      fourier (volume β L n).charge (volume β L n).coupling
        (relabel (projection L n) (p * sector L m))
  have ht (m : Counts L) :
      Tendsto (fun n => f n m) atTop (𝓝 (Current.weight (rate (-half β L)) m *
        Dipole.corr μ (p * sector L m))) :=
    (tendsto_full L beta_pos.le _).const_mul _
  have hb (n : ℕ) (m : Counts L) : ‖f n m‖ ≤ factor β m := by
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_mul,abs_negative,abs_of_nonneg (fourier_nonneg _ (volume β L n).nonneg _)]
    exact mul_le_of_le_one_right (factor_pos _).le (fourier_le_one _ _ _)
  have h := tendsto_tsum_of_dominated_convergence (f := f)
    (summable_weight (rate (half β L))) ht (Eventually.of_forall hb)
  rw [(remove μ L p).tsum_eq] at h
  exact h.congr fun n => (partial_series L n p).tsum_eq

theorem weakened_nonneg (p : Charge Site) : 0 ≤ weakened β μ L p :=
  ge_of_tendsto (tendsto_partial L p) (Eventually.of_forall fun n =>
    div_nonneg (coefficient_nonneg _ (coupling_nonneg L n) _) (partition_pos _ _ _).le)

omit [IsBoundaryPhase β] in
theorem vacuum_pos : 0 < weakened β μ L 1 := by
  have he : character (1 : Charge Site) = 1 := by
    ext x
    change re 1 = 1
    simp [re]
  rw [weakened,he,one_mul,law_apply]
  exact integral_exp_pos (((interaction (bond L) (-half β L)).continuous.comp field.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _))

theorem lower_temperature (p : Charge Site) :
    readCharge (freeState (β / 2)) p * weakened β μ L 1 ≤ weakened β μ L p := by
  refine le_of_tendsto_of_tendsto
    ((tendsto_full (β := β) L (half_pos beta_pos).le p).mul (tendsto_partial L 1))
    (tendsto_partial L p) (Eventually.of_forall fun n => ?_)
  let g := volume β L n
  let q := relabel (projection L n) p
  have hc : fourier g.charge (fun _ => β/2) q ≤ fourier g.charge (coupling β L n) q := by
    rw [fourier_eq,fourier_eq]
    exact comparison _ (fun _ => (half_pos beta_pos).le) (half_le L n) 1 q 1
  simp only [partialMoment,map_one,coefficient_one]
  refine (mul_le_mul_of_nonneg_right hc
    (div_nonneg (partition_pos _ _ _).le (partition_pos _ _ _).le)).trans_eq ?_
  exact div_mul_div_cancel₀ (partition_pos _ _ _).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
