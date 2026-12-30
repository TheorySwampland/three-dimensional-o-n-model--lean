module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Bridge.Limit

/-! Control the two matrix entries of a local replacement by a
single finite energy ratio on the row. The coefficient bound may
depend on the row and support, prior to the volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Edge.Coarse (act act_of_subset volume_limit act_bound cell coefficient join)

open Set

variable (β : Band)
local notation "rowLaw" => (XY.freeState β)

include β in
theorem eventually_total (l : Filter ℕ) (s : Finset Bit) :
    ∀ᶠ p in mesh l, s ⊆ Patch.total p :=
  ((selected_limit β l).eventually (eventually_ge_atTop s)).mono
    fun p hp => hp.trans (selected_subset β p)

theorem reduction_limit
    (l : Filter ℕ) {s : Finset Bit} (x y : Row s) :
    Tendsto (fun p : Index => reduction (data (sample β p.2.1)) s (Patch.total p \ s) x y)
      (mesh l) (𝓝 (localState (data rowLaw) s x y)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact (((Surface.Bridge.entry_limit β x y).comp (volume_limit l)).eventually_const_lt ha).mono
      fun p hp => hp.trans_le (Equator.Plane.Bridge.discard (sample β p.2.1) x y (Patch.total p))
  intro b hb
  obtain ⟨t,ht⟩ := ((tendsto_reduction_apply (data rowLaw) x y).eventually_lt_const hb).exists
  have hlim := (Surface.Bridge.reduction_limit β x y (t \ s)).comp (volume_limit l)
  have he := hlim.eventually_lt_const ht
  filter_upwards [he,eventually_total β l t] with p hp hfit
  exact (reduction_antitone (data (sample β p.2.1)) x y (sdiff_le_sdiff_right hfit)).trans_lt hp

variable {s : Finset Bit} (a b : Row s)

private theorem cell_le :
    ∃ C > 0, ∀ (t : Finset Bit), Disjoint s t → ∀ z : Row t,
      cell (data rowLaw) b z ≤ C ^ 2 * cell (data rowLaw) a z := by
  obtain ⟨F,hF,_,_,hr⟩ := Surface.Bridge.ratio β a b
  obtain ⟨P,hP⟩ := isCompact_univ.exists_bound_of_continuousOn (Equator.Plane.Bridge.continuous_pair hF).continuousOn
  let C := Real.sqrt (max 1 P)
  have hC : 0 < C := Real.sqrt_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C,hC,fun t ht z => ?_⟩
  have hU := (StatisticalMechanics.gibbs_iff_specification _ _).mp
    (XY.freeState_gibbs β) (Equator.Plane.Bridge.area s)
  rw [cell,cell,Equator.Plane.Bridge.entry,Equator.Plane.Bridge.entry,hr hU ht z,
    show C ^ 2 = max 1 P from Real.sq_sqrt (zero_le_one.trans (le_max_left _ _))]
  have hi : Integrable (Equator.Plane.Bridge.pair F) (rowLaw).toMeasure :=
    (Equator.Plane.Bridge.continuous_pair hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : ∀ σ, Equator.Plane.Bridge.pair F σ ≤ max 1 P := fun σ =>
    (le_abs_self _).trans ((hP σ (mem_univ σ)).trans (le_max_right _ _))
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using
    (setIntegral_mono_on hi.integrableOn (integrableOn_const (measure_ne_top _ _))
      ((Equator.Plane.Bridge.measurable_hit a).inter (Equator.Plane.Bridge.measurable_hit z))
      (fun σ _ => he σ))

theorem coefficient_control :
    ∃ C > 0, ∀ (t : Finset Bit), Disjoint s t → ∀ z : Row t,
      0 ≤ coefficient (data rowLaw) a b z ∧ coefficient (data rowLaw) a b z ≤ C ∧
      coefficient (data rowLaw) a b z * Real.sqrt (cell (data rowLaw) a z) =
        Real.sqrt (cell (data rowLaw) b z) := by
  obtain ⟨C,hC,hB⟩ := cell_le β a b
  refine ⟨C,hC,fun t ht z => ?_⟩
  have h := hB t ht z
  have hc : 0 ≤ coefficient (data rowLaw) a b z := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases ha : cell (data rowLaw) a z = 0
  · have hb : cell (data rowLaw) b z = 0 :=
      le_antisymm (h.trans_eq (by rw [ha,mul_zero])) measureReal_nonneg
    simp [coefficient,ha,hb,hC.le]
  have hh : 0 < Real.sqrt (cell (data rowLaw) a z) :=
    Real.sqrt_pos_of_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm ha))
  refine ⟨hc,(div_le_iff₀ hh).mpr ?_, div_mul_cancel₀ _ hh.ne'⟩
  have hr := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC.le] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse
end
