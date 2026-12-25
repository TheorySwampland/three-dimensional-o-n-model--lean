module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Arm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Count
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Gap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Mass
public import ONModel3D.StatisticalMechanics.Stiffness.Planar.Growth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Result

/-! Strict powers for the two-point function of the free XY state at every
temperature without magnetization, xy/endpoint.md (1). The two dyadic budgets
use the same losses. At the periodic susceptibility threshold this gives the
planar cases of the two-point decay. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar

open Filter MeasureTheory
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Budget (dyadicLog)
open scoped Topology

/-- The full argument at one boundary temperature. No assumption on the
approach from the disordered side enters. -/
theorem boundary_power {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState β ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      (∀ x : Site, spinTwoPoint ν x ≤ C * (1 + dist x 0) ^ (-1 - ε)) ∧
      ∀ R : ℕ, 0 < R → Critical.susceptibility ν R ≤ C * (R : ℝ) ^ (2 - ε) := by
  obtain ⟨D, hD⟩ := exists_loss hν
  obtain ⟨P, hP⟩ := Bridge.Arm.boundary_visit β
  have hs (n : ℕ) : (2 : ℝ) ^ dyadicLog (boxSum ν) n = boxSum ν (2 ^ n) :=
    Real.rpow_logb two_pos (by norm_num) (NonGaussian.Threshold.boxSum_pos hν _)
  have hy : ∃ τ : ℝ, 0 < τ ∧ ∃ C : ℝ, ∀ n : ℕ,
      dyadicLog (Charge.mass ν) n ≤ (1 - τ) * n + C := by
    refine hD.mass_power (record_gap hν) (mass_step hν) ?_
    obtain ⟨C, hC, h⟩ := mass_square hν
    refine ⟨C, hC, fun n => ?_⟩
    have he : (2 : ℝ) ^ dyadicLog (Charge.mass ν) n = Charge.mass ν (2 ^ n) :=
      Real.rpow_logb two_pos (by norm_num) (Charge.mass_pos hν _)
    rw [he]
    refine (h n).trans_eq (congrArg (C * ·) (Finset.sum_congr rfl fun i _ => ?_))
    rw [Real.rpow_sub two_pos, mul_comm 2, Real.rpow_mul zero_le_two, hs, mul_comm 3,
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
    norm_cast
  obtain ⟨C, hC, hc, hf, hn⟩ := local_step hν hP (by norm_num : (0 : ℝ) < 1 / 2)
  have hg := NonGaussian.Threshold.dyadic_bounds (NonGaussian.Threshold.state_of_free hν)
  exact dyadic_decay hν (hD.linear hg.1 hg.2 le_rfl hC hc hf hn (visit_upper hν hP hy))

/-- Zero magnetization persists up to and including the onset of order. -/
theorem boundary_at_critical : IsBoundaryPhase (criticalBeta 2) := by
  have hb := criticalBeta_pos 2
  refine NonGaussian.Threshold.boundaryPhase_of_divergent hb
    (zero_of_le_critical_of_two_le le_rfl hb le_rfl) (XY.freeState_free hb.le) ?_
  have h : criticalBeta 2 ∈ PhaseDiagram.Threshold.freeDivergence := by
    rw [PhaseDiagram.Threshold.freeDivergence_eq_Ici]
    exact PhaseDiagram.Threshold.betaChi_le_critical
  exact h.2

/-- One exponent and one constant for the whole disordered phase of the XY model
and its endpoint. -/
theorem free_power_decay :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β → β ≤ criticalBeta 2 →
      ∀ x : Site, spinTwoPoint (XY.freeState β) x ≤ C * (1 + dist x 0) ^ (-1 - ε) := by
  have := boundary_at_critical
  obtain ⟨ε, hε, C, hC, h, _⟩ := boundary_power (XY.freeState_free (criticalBeta_pos 2).le)
  exact ⟨ε, hε, C, hC, fun β hb hl x =>
    (PhaseDiagram.Threshold.free_twoPoint_mono hb.le hl x).trans (h x)⟩

/-- The planar case of the axial decay at the susceptibility threshold. -/
theorem star_axial_decay (i : Fin 3) :
    Tendsto (fun R : ℕ => (R : ℝ) * spinTwoPoint
      (isotropicState 2 (PhaseDiagram.Threshold.betaStar 2)) (Pi.single i (R : ℤ)))
      atTop (𝓝 0) := by
  have h := PhaseDiagram.Threshold.state_at_star (N := 2) le_rfl
  exact Stiffness.axial_decay h.pos h.zero h.stationary h.gibbs i

/-- The planar case of the strict powers at the susceptibility threshold. -/
theorem star_power :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R →
      (∀ i : Fin 3, spinTwoPoint (isotropicState 2 (PhaseDiagram.Threshold.betaStar 2))
        (Pi.single i (R : ℤ)) ≤ C * (R : ℝ) ^ (-1 - ε)) ∧
      Critical.susceptibility (isotropicState 2 (PhaseDiagram.Threshold.betaStar 2)) R ≤
        C * (R : ℝ) ^ (2 - ε) := by
  have he : isotropicState 2 (PhaseDiagram.Threshold.betaStar 2) =
      XY.freeState NonGaussian.betaChi := by
    rw [NonGaussian.Threshold.betaChi_eq, ← PhaseDiagram.Threshold.planar_threshold.2.1]
    have hb := PhaseDiagram.Threshold.betaStar_pos (N := 2) le_rfl
    exact (XY.freeState_eq_isotropic hb.le (uniqueIsotropic_two hb)).symm
  obtain ⟨ε, hε, C, hC, h, hX⟩ := boundary_power NonGaussian.Threshold.free_at_chi
  rw [he]
  refine ⟨ε, hε, C, hC, fun R hR => ⟨fun i => (h _).trans ?_, hX R hR⟩⟩
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hd : (R : ℝ) ≤ dist (Pi.single i (R : ℤ) : Site) 0 := by
    simpa using QFTInfra.LatticeMaximalCorrelation.coord_le_dist_zero (Pi.single i (R : ℤ)) i
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr (by linarith)
    (by linarith)) hC.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar
