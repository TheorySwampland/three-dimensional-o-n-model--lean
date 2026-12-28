module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Magnetization

/-!
# Local partition ratios at the susceptibility scale

Both estimates use the unit of the true-spin report and are
uniform in the volume, the deleted bonds and the exterior field.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem local_bound (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) {B : ℝ} (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ (x : Site) (Ω : Finset Site)
      (o : ↥Ω) (L : ↥(incidentBonds Ω) → ℝ), 0 ≤ L → L ≤ XY.freeCoupling betaChi Ω Ω →
      ∀ H : Site → ℝ, 0 ≤ H → (∀ y ∈ move x (box (8*s)), H y ≤ B / Report.unit ν s) →
      let W := graphWeight (first o) (last o) L
      (∀ i : ↥Ω, i.val ∈ move x (box (4*s)) → m W H i ≤ C * Report.unit ν s / (s : ℝ)^3) ∧
      (∀ G : Site → ℝ, 0 ≤ G → (∀ y ∉ move x (box s), G y = 0) →
        (∀ y ∈ move x (box s), H y + G y ≤ B / Report.unit ν s) →
        Z W (H + G) ≤ C * Z W H) := by
  obtain ⟨A, ha, hm⟩ := magnetization hν ht
  let C := max (A+B) (Real.exp (27 * B * (A+B)))
  refine ⟨C, (Real.exp_pos _).trans_le (le_max_right ..), ?_⟩
  filter_upwards [hm, eventually_gt_atTop 0] with s hs hs'
  intro x Ω o L hL hle H hH h W
  have hu := Report.unit_pos hν hs'
  constructor
  · intro i hi
    exact (hs x Ω o L hL hle H hH B hb h i hi).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hu.le)
        (by positivity))
  intro G hG hsupp hcap
  have hplus : ∀ y ∈ move x (box (8*s)), (H+G) y ≤ B / Report.unit ν s := by
    intro y hy
    by_cases hc : y ∈ move x (box s)
    · exact hcap y hc
    simpa only [Pi.add_apply, hsupp y hc, add_zero] using h y hy
  have hp := hs x Ω o L hL hle (H+G) (add_nonneg hH hG) B hb hplus
  have sub : move x (box s) ⊆ move x (box (4*s)) :=
    Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega))
  have hd := partition_bound (first o) (last o) L hν hs' (add_nonneg ha.le hb)
    hb hH hG hsupp hcap (fun i hi => hp i (sub hi))
  exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Z_pos ..).le)

theorem bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ (x : Site) (Ω : Finset Site)
      (o : ↥Ω) (L : ↥(incidentBonds Ω) → ℝ), 0 ≤ L → L ≤ XY.freeCoupling betaChi Ω Ω →
      ∀ H : Site → ℝ, 0 ≤ H → (∀ y ∈ move x (box (8*s)), H y ≤ 1 / Report.unit ν s) →
      let W := graphWeight (first o) (last o) L
      (∀ i : ↥Ω, i.val ∈ move x (box (4*s)) → m W H i ≤ C * Report.unit ν s / (s : ℝ)^3) ∧
      (∀ G : Site → ℝ, 0 ≤ G → (∀ y ∉ move x (box s), G y = 0) →
        (∀ y ∈ move x (box s), H y + G y ≤ 1 / Report.unit ν s) →
        Z W (H + G) ≤ C * Z W H) :=
  local_bound hν ht zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
