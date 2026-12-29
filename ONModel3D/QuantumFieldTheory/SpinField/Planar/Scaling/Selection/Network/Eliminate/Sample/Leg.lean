module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Twist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The deterministic axial unit controls the one-leg prediction on
any fixed positive physical shell radius, uniformly over realizing sequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample

open Critical Collision Filter MeasureTheory NonGaussian NonGaussian.Threshold Stress.Fixed
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid (axialUnit axialUnit_ratio line Growth)
open scoped Topology

theorem leg {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {R : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ {a : ℕ → Spacing} {r : ℕ → ℕ}, Vanishing a →
      Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q) →
      Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 R) →
      ∀ᶠ n in atTop, ∀ i : Fin 2,
        prediction (fun σ => (axialUnit hν (a n)).val * (σ 0).val i) (r n) ≤ C := by
  obtain ⟨_, hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨c, hc, hdensity⟩ := hg.anchor
  obtain ⟨A, hA, hArm⟩ := Construction.oneArmPrediction hν Current.bounded_twist
  have hunit := hg.unit hν hS hp hQ
  let L := ((Real.sqrt (line Q 1))⁻¹)^2 * (2 * line Q R)
  let D := |L| + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (abs_nonneg L) zero_lt_one
  refine ⟨A * Real.sqrt (D/c), mul_nonneg hA.le (Real.sqrt_nonneg _), ?_⟩
  intro a r ha hl hr
  have hzero : Tendsto (fun n => Stress.position (a n) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n => ?_
    funext j
    simp [Stress.position]
  have hprobe : Tendsto (fun n => (probeUnit ν S p (a n)).val^2 * axial ν (r n))
      atTop (𝓝 (2 * line Q R)) := by
    simpa only [axial, line, axisPoint, sub_zero] using!
      Equator.Magnetic.twoPoint_limit hν hS hp ha hl (axis_ne hR)
        (Thermal.Reheat.position_axis hr) hzero
  have hax : Tendsto (fun n => (axialUnit hν (a n)).val^2 * axial ν (r n))
      atTop (𝓝 L) := by
    refine (((axialUnit_ratio hν hS hp ha hl hunit).pow 2).mul hprobe).congr fun n => ?_
    rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (probeUnit ν S p (a n)).property.ne')]
  have ht := tendsto_radius_steps ha hR hr
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually hArm,
    hax.eventually_lt_const ((le_abs_self L).trans_lt (lt_add_one _))] with n hn hpred hax' i
  let z := (axialUnit hν (a n)).val
  have hz : 0 < z := (axialUnit hν (a n)).property
  have hsq : (z * Real.sqrt (boxDensity ν (r n)))^2 ≤ D/c := by
    rw [mul_pow, Real.sq_sqrt (boxDensity_pos hν hn).le]
    apply (le_div_iff₀ hc).mpr
    calc
      z^2 * boxDensity ν (r n) * c = z^2 * (c * boxDensity ν (r n)) := by ring
      _ ≤ z^2 * axial ν (r n) := mul_le_mul_of_nonneg_left (hdensity _ hn) (sq_nonneg _)
      _ ≤ D := hax'.le
  have hnorm : z * Real.sqrt (boxDensity ν (r n)) ≤ Real.sqrt (D/c) :=
    le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (div_nonneg hD.le hc.le)).symm)
      (Real.sqrt_nonneg _)
  change prediction (z • (fun σ => (σ 0).val i : Observable)) (r n) ≤ _
  rw [prediction_smul, abs_of_pos hz]
  exact (mul_le_mul_of_nonneg_left (hpred i) hz.le).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hnorm hA.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
end
