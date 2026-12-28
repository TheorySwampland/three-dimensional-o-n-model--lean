module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Numerator

/-!
# Changing a positive field in one cube

The pointwise maximum is an admissible local addition to the
original field and dominates both profiles.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r L : ℕ}

open Critical (slidingConstant slidingConstant_pos)
open NonGaussian.Threshold (boxSum_pos boxSum_scale)
open LayerBridge.Twist (graphWeight)

theorem unit_scale (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hrl : r ≤ L) :
    Report.unit ν L ≤ Real.sqrt slidingConstant * ((L : ℝ) / r)^3 * Report.unit ν r := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hl' : 0 < (L : ℝ) := Nat.cast_pos.mpr (hr.trans_le hrl)
  have hx := boxSum_pos hν r
  have hy := boxSum_pos hν L
  have hC := slidingConstant_pos
  have h : boxSum ν L / (L : ℝ)^3 ≤ slidingConstant * (boxSum ν r / (r : ℝ)^3) := by
    rw [pow_succ _ 2, pow_succ _ 2, ← div_div, ← div_div, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (boxSum_scale hν hr hrl) hl'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hr' (Nat.cast_le.mpr hrl))
  rw [Report.unit, Report.unit]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  calc
    _ = (L : ℝ)^6 * (boxSum ν L / (L : ℝ)^3) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (L : ℝ)^6)).trans_eq
      (by field_simp)

/-- On the exterior of the changed cube the new profile may be
arbitrarily smaller than the original one. -/
theorem replace (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ (x : Site) (Ω : Finset Site)
      (o : ↥Ω) (L : ↥(incidentBonds Ω) → ℝ), 0 ≤ L → L ≤ XY.freeCoupling betaChi Ω Ω →
      ∀ F G u : Site → ℝ, 0 ≤ F → 0 ≤ G → 0 ≤ u →
      (∀ y ∈ move x (box (8*s)), F y ≤ 1 / Report.unit ν s) →
      (∀ y ∈ move x (box s), G y ≤ 1 / Report.unit ν s) →
      (∀ y ∉ move x (box s), G y ≤ F y) →
      ∀ i : ↥Ω, let W := graphWeight (first o) (last o) L
        Positive.U W F u i ≤ C * Positive.U W G u i := by
  obtain ⟨C, hc, hb⟩ := bound hν ht
  refine ⟨C, hc, ?_⟩
  filter_upwards [hb] with s hs
  intro x Ω o L hL hle F G u hf hg hu hcap hnew hdown i W
  let d : Site → ℝ := fun y => max (F y) (G y) - F y
  have hd : 0 ≤ d := fun _ => sub_nonneg.mpr (le_max_left ..)
  have he (y : Site) : F y + d y = max (F y) (G y) := add_sub_cancel ..
  have hn (y : Site) (hy : y ∉ move x (box s)) : d y = 0 := by
    rw [show d y = max (F y) (G y) - F y by rfl, max_eq_left (hdown y hy), sub_self]
  have hsub : move x (box s) ⊆ move x (box (8*s)) :=
    Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega))
  have hcost := (hs x Ω o L hL hle F hf hcap).2 d hd hn
    (fun y hy => (he y).le.trans (max_le (hcap y (hsub hy)) (hnew y hy)))
  exact Positive.U_replace _ _ hL hf hg hu (le_add_of_nonneg_right hd)
    (fun y => (le_max_right ..).trans (he y).ge) hcost i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
