module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translation and positive rescaling preserve the scale-gap integral.
The factor from scaling the three-dimensional balls cancels the
radial measure factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume

open MeasureTheory Metric Set QFTInfra.Foundation
open scoped ENNReal Pointwise

variable {ι : Type*}

theorem dist_center (x y : Point 2) : dist (center x) (center y) = radius (x-y) := by
  rw [dist_eq_norm,show center x - center y = center (x-y) from rfl]
  simp [center,radius,EuclideanSpace.norm_eq]

theorem unitVolume_eq : unitVolume = 4 * Real.pi / 3 := by
  rw [unitVolume,measureReal_def,EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal (show 0 ≤ Real.pi*4/3 by positivity),mul_comm]

theorem balls_translate (z : ι → Point 2) (s : ι → ℝ) (b : Point 2) (u : ℝ) :
    (fun x : Space => x + center b) ⁻¹' balls (fun i => z i + b) s u = balls z s u := by
  ext x
  simp only [balls,mem_preimage,mem_iUnion,mem_ofPred_eq,mem_ball]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [show center (z i+b) = center (z i)+center b from rfl,
    dist_eq_norm,add_sub_add_right_eq_sub,← dist_eq_norm]

variable [Fintype ι]

theorem measurableSet_balls (z : ι → Point 2) (s : ι → ℝ) (u : ℝ) :
    MeasurableSet (balls z s u) := by
  refine MeasurableSet.iUnion fun i => ?_
  by_cases h : s i ≤ u
  · simpa only [h,true_and,Set.ofPred_mem_eq] using
      (measurableSet_ball : MeasurableSet (ball (center (z i)) u))
  · simp [h]

theorem mass_translate (z : ι → Point 2) (s : ι → ℝ) (b : Point 2) (u : ℝ) :
    mass (fun i => z i + b) s u = mass z s u := by
  rw [mass,mass,measureReal_def,measureReal_def,← balls_translate z s b u,
    (measurePreserving_add_right volume (center b)).measure_preimage
      (measurableSet_balls (fun i => z i + b) s u).nullMeasurableSet]

theorem omega_translate (z : ι → Point 2) (s : ι → ℝ) (b : Point 2) (D : ℝ) :
    omega (fun i => z i + b) s D = omega z s D := by
  simp only [omega,density,mass_translate]

omit [Fintype ι] in
theorem balls_scale (z : ι → Point 2) (s : ι → ℝ) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    balls (fun i => a • z i) (fun i => a*s i) (a*u) = a • balls z s u := by
  have he (x : Space) : a • x ∈ balls (fun i => a • z i) (fun i => a*s i) (a*u) ↔
      x ∈ balls z s u := by
    simp only [balls,mem_iUnion,mem_ofPred_eq,mem_ball]
    refine exists_congr fun i => ?_
    have hd : dist (a • x) (center (a • z i)) = a * dist x (center (z i)) := by
      rw [show center (a • z i) = a • center (z i) from rfl,dist_eq_norm,← smul_sub,
        norm_smul,Real.norm_of_nonneg ha.le,← dist_eq_norm]
    rw [hd,mul_le_mul_iff_right₀ ha,mul_lt_mul_iff_right₀ ha]
  ext x
  constructor
  · intro hx
    have hx' : a • (a⁻¹ • x) = x := smul_inv_smul₀ ha.ne' x
    have hy : a • (a⁻¹ • x) ∈ balls (fun i => a • z i) (fun i => a*s i) (a*u) := by
      rwa [hx']
    exact ⟨a⁻¹ • x,(he _).mp hy,hx'⟩
  rintro ⟨y,hy,rfl⟩
  exact (he _).mpr hy

omit [Fintype ι] in
theorem mass_scale (z : ι → Point 2) (s : ι → ℝ) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    mass (fun i => a • z i) (fun i => a*s i) (a*u) = a^3 * mass z s u := by
  rw [mass,mass,balls_scale z s ha,measureReal_def,measureReal_def,
    Measure.addHaar_smul_of_nonneg volume ha.le,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ha.le _)]

omit [Fintype ι] in
theorem density_scale (z : ι → Point 2) (s : ι → ℝ) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    density (fun i => a • z i) (fun i => a*s i) (a*u) = a⁻¹ * density z s u := by
  rw [density,density,mass_scale z s ha,mul_pow]
  by_cases hu : u = 0
  · simp [hu]
  · field_simp

omit [Fintype ι] in
theorem omega_scale (z : ι → Point 2) (s : ι → ℝ) {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) :
    omega (fun i => a • z i) (fun i => a*s i) (a*D) = omega z s D := by
  let f := density (fun i => a • z i) (fun i => a*s i)
  have h : (∫ u in (0:ℝ)..D, f (a*u)) = a⁻¹ * ∫ u in (0:ℝ)..D, density z s u := by
    simp only [f,density_scale z s ha,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left _ ha.ne',mul_zero,smul_eq_mul] at h
  rw [omega,omega,← intervalIntegral.integral_of_le (mul_nonneg ha.le hD),
    ← intervalIntegral.integral_of_le hD]
  exact mul_left_cancel₀ (inv_ne_zero ha.ne') h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume
end
