module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cost

/-!
# Magnetization at the natural dose

Within the test cube the cost is bounded by the dose times the
free-state susceptibility. All other fields are dominated by a
single aligned boundary, uniformly in their strengths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight)
open NonGaussian.Threshold (boxDensity boxSum_pos)
open Scaling.Thermal.Dose (arm arm_translate)
open Critical (mem_box_norm)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ} {B C : ℝ}
    {L : ↥(incidentBonds Ω) → ℝ} {H : Site → ℝ} {x : Site}

theorem near (hν : IsFreeBoundaryState betaChi ν) (o : ↥Ω)
    (hL : 0 ≤ L) (hle : L ≤ XY.freeCoupling betaChi Ω Ω) (hH : 0 ≤ H)
    (i : ↥Ω) (hB : 0 ≤ B) (hb : ∀ y ∈ move i.val (box s), H y ≤ B) :
    m (graphWeight (first o) (last o) L) H i ≤ arm betaChi (box s) 0 + B * boxSum ν s := by
  refine (split hν o hL hle hH i hB hb).trans (add_le_add ?_ le_rfl)
  rw [← arm_translate betaChi (box s) i.val]
  have hi : i.val ∈ move i.val (box s) := by
    simpa using (mem_move i.val 0).mpr (show (0 : Site) ∈ box s from mem_box_norm.mpr (by simp))
  exact m_exterior o hL hle (outside_nonneg _ hH)
    (fun _ h => ite_eq_left h) i hi

theorem arm_unit (hν : IsFreeBoundaryState betaChi ν) (hs : 0 < s) (hC : 0 ≤ C)
    (h : arm betaChi (box s) 0 ^ 2 ≤ C * boxDensity ν s) :
    arm betaChi (box s) 0 ≤ Real.sqrt C * Report.unit ν s / (s : ℝ)^3 := by
  have hu := Report.unit_pos hν hs
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hx := boxSum_pos hν s
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, mul_pow, Real.sq_sqrt hC, Report.unit, Real.sq_sqrt (by positivity)]
  refine h.trans_eq ?_
  rw [boxDensity]
  field_simp

theorem unit_sum (hν : IsFreeBoundaryState betaChi ν) (hs : 0 < s) (B : ℝ) :
    B / Report.unit ν s * boxSum ν s = B * Report.unit ν s / (s : ℝ)^3 := by
  have hu := Report.unit_pos hν hs
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have he : Report.unit ν s ^ 2 = (s : ℝ)^3 * boxSum ν s :=
    Real.sq_sqrt (mul_nonneg (by positivity) (boxSum_pos hν s).le)
  field_simp
  rw [he]
  ring

theorem shifted {y : Site} (hy : y ∈ move x (box (4*s))) :
    move y (box s) ⊆ move x (box (8*s)) := by
  intro z hz
  obtain ⟨v, hv, he⟩ := Finset.mem_map.mp hy
  change x + v = y at he
  obtain ⟨w, hw, hw'⟩ := Finset.mem_map.mp hz
  change y + w = z at hw'
  rw [← hw', ← he, add_assoc, mem_move]
  exact Shell.Arm.move_subset hv (by omega) ((mem_move v w).mpr hw)

theorem magnetization (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ s : ℕ in atTop, ∀ (x : Site) (Ω : Finset Site) (o : ↥Ω)
      (L : ↥(incidentBonds Ω) → ℝ), 0 ≤ L → L ≤ XY.freeCoupling betaChi Ω Ω →
      ∀ (H : Site → ℝ), 0 ≤ H → ∀ B : ℝ, 0 ≤ B →
      (∀ y ∈ move x (box (8*s)), H y ≤ B / Report.unit ν s) →
      ∀ i : ↥Ω, i.val ∈ move x (box (4*s)) →
        m (graphWeight (first o) (last o) L) H i ≤ (A+B) * Report.unit ν s / (s : ℝ)^3 := by
  obtain ⟨_, hD, hc⟩ := cost_inner ht
  obtain ⟨C, hC, he⟩ := Scaling.Thermal.Dose.oneArm_of_cost hν hD
    (eventually_atTop.2 ⟨2,hc⟩)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with s hs hs'
  intro x Ω o L hL hle H hH B hB hb i hi
  have hu := Report.unit_pos hν hs'
  rw [add_mul, add_div, ← unit_sum hν hs' B]
  exact (near hν o hL hle hH i (div_nonneg hB hu.le)
    (fun y hy => hb y (shifted hi hy))).trans
      (add_le_add (arm_unit hν hs' hC.le hs) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
