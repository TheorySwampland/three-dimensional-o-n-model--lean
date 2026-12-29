module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Reduction

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Filter MeasureTheory Set UniqueCFT.Entropy
open Equator.Plane (Bit data sample)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open scoped Topology

/-- The joint weight of the two fixed, disjoint digit patterns. -/
def cell (ν : ProbabilityMeasure (Bit → Bool)) {s t : Finset Bit} (x : Row s) (z : Row t) : ℝ :=
  ν.toMeasure.real (cylinder x ∩ cylinder z)

/-- The coefficient of the smaller square-root vector on an exterior cell. -/
def coefficient (ν : ProbabilityMeasure (Bit → Bool)) {s t : Finset Bit}
    (a b : Row s) (z : Row t) : ℝ :=
  Real.sqrt (cell ν b z) / Real.sqrt (cell ν a z)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit} (a b : Row s)

private theorem cell_le (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > 0, ∀ (t : Finset Bit), Disjoint s t → ∀ z : Row t,
      cell (data ν) b z ≤ C ^ 2 * cell (data ν) a z := by
  obtain ⟨F,hF,_,_,hr⟩ := Equator.Plane.Bridge.ratio a b
  obtain ⟨P,hP⟩ := isCompact_univ.exists_bound_of_continuousOn (Equator.Plane.Bridge.continuous_pair hF).continuousOn
  let C := Real.sqrt (max 1 P)
  have hC : 0 < C := Real.sqrt_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C,hC,fun t ht z => ?_⟩
  have hU := (StatisticalMechanics.gibbs_iff_specification _ _).mp
    (StatisticalMechanics.free_isGibbs hν) (Equator.Plane.Bridge.area s)
  rw [cell,cell,Equator.Plane.Bridge.entry,Equator.Plane.Bridge.entry,hr hU ht z,
    show C ^ 2 = max 1 P from Real.sq_sqrt (zero_le_one.trans (le_max_left _ _))]
  have hi : Integrable (Equator.Plane.Bridge.pair F) ν.toMeasure :=
    (Equator.Plane.Bridge.continuous_pair hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : ∀ σ, Equator.Plane.Bridge.pair F σ ≤ max 1 P := fun σ =>
    (le_abs_self _).trans ((hP σ (mem_univ σ)).trans (le_max_right _ _))
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using
    (setIntegral_mono_on hi.integrableOn (integrableOn_const (measure_ne_top _ _))
      ((Equator.Plane.Bridge.measurable_hit a).inter (Equator.Plane.Bridge.measurable_hit z))
      (fun σ _ => he σ))

theorem coefficient_control (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > 0, ∀ (t : Finset Bit), Disjoint s t → ∀ z : Row t,
      0 ≤ coefficient (data ν) a b z ∧ coefficient (data ν) a b z ≤ C ∧
      coefficient (data ν) a b z * Real.sqrt (cell (data ν) a z) =
        Real.sqrt (cell (data ν) b z) := by
  obtain ⟨C,hC,hB⟩ := cell_le a b hν
  refine ⟨C,hC,fun t ht z => ?_⟩
  have h := hB t ht z
  have hc : 0 ≤ coefficient (data ν) a b z := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases ha : cell (data ν) a z = 0
  · have hb : cell (data ν) b z = 0 :=
      le_antisymm (h.trans_eq (by rw [ha,mul_zero])) measureReal_nonneg
    simp [coefficient,ha,hb,hC.le]
  have hh : 0 < Real.sqrt (cell (data ν) a z) :=
    Real.sqrt_pos_of_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm ha))
  refine ⟨hc,(div_le_iff₀ hh).mpr ?_, div_mul_cancel₀ _ hh.ne'⟩
  have hr := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC.le] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end
