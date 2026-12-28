module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.GridDecay
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Discrete
import Mathlib.Tactic.FieldSimp

/-! The two-point density of a row in its own box unit. Integrating the
common-position average gives the exact lattice second moment with both
cell volumes accounted for. No spatial regularity of a limiting field
is used in this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Decay.Flat OrderedPhase OrderedPhase.Rotation
open scoped Topology

def pairDensity (β : Band) (j : ℕ) (z : Point 2) : ℝ :=
  (varianceUnit _ (input β).positive.twoPoint_nonneg (mesh j)).val ^ 2 *
    spinTwoPoint (XY.freeState β) (index (scale j) z) / 2

theorem pairDensity_nonneg (β : Band) (j : ℕ) (z : Point 2) : 0 ≤ pairDensity β j z :=
  div_nonneg (mul_nonneg (sq_nonneg _) ((input β).positive.twoPoint_nonneg _)) zero_le_two

theorem measurable_pairDensity (β : Band) (j : ℕ) : Measurable (pairDensity β j) :=
  (measurable_const.mul ((measurable_of_countable (spinTwoPoint (XY.freeState β))).comp
    (measurable_index (scale j)))).div_const 2

theorem scale_inv (j : ℕ) : (scale j).val⁻¹ = (mesh j).val := by
  change ((mesh j).val⁻¹)⁻¹ = _
  exact inv_inv _

private theorem multiplier_sq (β : Band) (j : ℕ) :
    multiplier β j ^ 2 * (scale j).val =
      (varianceUnit _ (input β).positive.twoPoint_nonneg (mesh j)).val ^ 2 := by
  have hpow : ((scale j).val ^ (-(5 : ℝ) / 2)) ^ 2 = (scale j).val⁻¹ ^ 5 := by
    rw [← Real.rpow_mul_natCast (scale j).property.le,
      show -(5 : ℝ)/2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (scale j).property.le, Real.rpow_natCast, inv_pow]
  unfold multiplier factor
  rw [div_pow, ← show scale j = inverseMesh (mesh j) from rfl, hpow, ← scale_inv]
  have := (scale j).property.ne'
  field_simp

theorem pairDensity_eq (β : Band) (j : ℕ) (z : Point 2) :
    pairDensity β j z = multiplier β j ^ 2 *
      gridKernel (Spectral.corr (XY.freeState β) (Spectral.probe (XY.freeState β) first))
        (scale j) z := by
  rw [pairDensity, gridKernel, ← mul_assoc, multiplier_sq, ← first_corr]
  ring

theorem integrable_pairDensity_mul (β : Band) (j : ℕ) {f : RealTest}
    (hf : HasCompactSupport ⇑f) :
    Integrable (fun z => pairDensity β j z * gridAverage (scale j) f f z) := by
  simp only [pairDensity_eq, mul_assoc]
  exact (integrable_grid_pair _ _ _ _ hf hf).const_mul _

theorem grid_variance {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun i => ∫ z, pairDensity (b i) (u i) z * gridAverage (scale (u i)) f f z) atTop
      (𝓝 (∫ ω, (ω (directionTest first f)) ^ 2 ∂P.toMeasure)) := by
  have ht : HasFieldLimit atTop (fun i => (XY.freeState (b i)).map
      (fun σ => multiplier (b i) (u i) • fluctuation 0 (scale (u i)) σ)) P := hl
  have hv := (ht.2 2 fun _ => directionTest first f).2.2
  simp only [OrderedPhase.Flat.mixedMoment_smul_fluctuation] at hv
  simp only [mixedMoment, Fin.prod_univ_two, ← sq] at hv
  refine hv.congr fun i => ?_
  have he := fluctuation_pair_discrete (input (b i)).reflected.stationary first (scale (u i)) f f hf hf
  rw [magnetization_free (XY.freeState_free (in_band (b i).property).1.le)] at he
  simp only [← sq] at he
  simp only [pairDensity_eq, mul_assoc, integral_const_mul, mul_pow, he,
    integral_grid_pair _ _ f f hf hf]

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

theorem snap_position (j : ℕ) (z : Point 2) :
    latticePoint (mesh j).val (index (scale j) z) = snap (scale j) z := by
  rw [snap, samplePoint_eq_latticePoint, scale_inv]

theorem pairDensity_bound (β : Band) (j : ℕ) {t : ℝ} (ht : 0 < t)
    {z : Point 2} (hz : t ≤ ‖snap (scale j) z‖) :
    pairDensity β j z ≤ gridDecayConstant * (t⁻¹ ^ 3 + t⁻¹) / 2 := by
  have hf : t ≤ dist (latticePoint (mesh j).val 0)
      (latticePoint (mesh j).val (index (scale j) z)) := by
    rw [show latticePoint (mesh j).val 0 = 0 by ext; simp [latticePoint],
      dist_zero_left, snap_position]
    exact hz
  have hi := input β
  have h := grid_spinTwoPoint hi.reflected hi.symmetric hi.positive.twoPoint_nonneg
    (mesh j) 0 (index (scale j) z) ht hf
  rw [sub_zero, ← cell_volume_mul_unit hi.positive.twoPoint_nonneg, mul_pow, ← pow_mul,
    mul_assoc, mul_comm _ ((mesh j).val ^ 6)] at h
  exact div_le_div_of_nonneg_right (le_of_mul_le_mul_left h (pow_pos (mesh j).property 6)) zero_le_two

theorem pairDensity_far (β : Band) (j : ℕ) {t : ℝ} (ht : 0 < t) (ha : (mesh j).val ≤ t)
    {z : Point 2} (hz : 2 * t ≤ ‖z‖) :
    pairDensity β j z ≤ gridDecayConstant * (t⁻¹ ^ 3 + t⁻¹) / 2 := by
  apply pairDensity_bound β j ht
  have h := snap_near (scale j) z
  rw [norm_sub_rev, scale_inv] at h
  linarith only [h, ha, hz, norm_le_norm_sub_add z (snap (scale j) z)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
