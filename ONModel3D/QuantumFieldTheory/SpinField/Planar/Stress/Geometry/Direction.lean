module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Exact cancellation of the shrinking separation in the three-point
polarization. The remaining direction has a nonzero limit at the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Geometry

open Filter Matrix

/-- The angular tensor does not depend on a positive radial rescaling. -/
def angular (v : Point 2) : Tensor :=
  (radius v ^ 2)⁻¹ • vecMulVec v v - (1 / 3 : ℝ) • (1 : Tensor)

theorem angular_smul {t : ℝ} (ht : 0 < t) (v : Point 2) : angular (t • v) = angular v := by
  rw [angular, angular, radius_smul ht.le, smul_vecMulVec, vecMulVec_smul, smul_smul,
    smul_smul]
  congr 2
  rw [mul_pow, mul_inv]
  field_simp

theorem continuousAt_angular {v : Point 2} (hv : v ≠ 0) : ContinuousAt angular v := by
  have hq : Continuous fun u : Point 2 => vecMulVec u u :=
    continuous_id.matrix_vecMulVec continuous_id
  exact (((continuous_radius.continuousAt.pow 2).inv₀
    (pow_ne_zero _ (radius_pos hv).ne')).smul hq.continuousAt).sub continuousAt_const

/-- Numerator of the difference of two inversions after dividing by twice
the half-distance. -/
def secant (y v : Point 2) (h : ℝ) : Point 2 :=
  (radius y ^ 2 + h ^ 2) • v - (2 * (y ⬝ᵥ v)) • y

theorem secant_zero {y : Point 2} (hy : y ≠ 0) (v : Point 2) :
    secant y v 0 = radius y ^ 2 • (reflection y *ᵥ v) := by
  have hr := (radius_pos hy).ne'
  rw [secant, reflection_apply]
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

theorem inversion_secant {y v : Point 2} {h : ℝ} (hv : radius v = 1)
    (hp : h • v ≠ y) (hn : -(h • v) ≠ y) :
    inversion (h • v - y) - inversion (-(h • v) - y) =
      (2 * h / (radius (h • v - y) ^ 2 * radius (-(h • v) - y) ^ 2)) • secant y v h := by
  have hrp := (radius_pos (sub_ne_zero.mpr hp)).ne'
  have hrn := (radius_pos (sub_ne_zero.mpr hn)).ne'
  have hu : v ⬝ᵥ v = 1 := by rw [← radius_sq, hv, one_pow]
  funext i
  simp only [inversion, secant, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  field_simp
  simp only [radius_sq, sub_dotProduct, dotProduct_sub, neg_dotProduct, dotProduct_neg,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm v y, hu]
  ring

theorem near_antipodal {y : Point 2} (hy : y ≠ 0) (v : Point 2) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h • v ≠ y ∧ -(h • v) ≠ y := by
  have hv : Tendsto (fun h : ℝ => h • v) (𝓝[>] 0) (𝓝 (0 : Point 2)) := by
    have h : Continuous fun h : ℝ => h • v := by fun_prop
    simpa using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hn := hv.neg
  rw [neg_zero] at hn
  exact (eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((hv.eventually_ne hy.symm).and (hn.eventually_ne hy.symm))

/-- A tensor at a fixed nonzero spectator sees the reflected unit direction
as an antipodal magnetic pair collapses to the origin. -/
theorem tendsto_threePointPolarization {y v : Point 2} (hy : y ≠ 0) (hv : radius v = 1) :
    Tendsto (fun h : ℝ => threePointPolarization y (h • v) (-(h • v))) (𝓝[>] 0)
      (𝓝 (vecMulVec (reflection y *ᵥ v) (reflection y *ᵥ v) - (1 / 3 : ℝ) • (1 : Tensor))) := by
  have hr := radius_pos hy
  have hr' : radius (reflection y *ᵥ v) = 1 := (radius_reflected hy v).trans hv
  have hne : reflection y *ᵥ v ≠ 0 := by
    intro h
    simp [h, radius] at hr'
  have hsec : secant y v 0 ≠ 0 := by
    rw [secant_zero hy]
    exact smul_ne_zero (pow_ne_zero _ hr.ne') hne
  have hlim : Tendsto (fun h : ℝ => angular (secant y v h)) (𝓝[>] 0)
      (𝓝 (angular (secant y v 0))) := by
    have hc : Continuous (secant y v) := by unfold secant; fun_prop
    exact (continuousAt_angular hsec).tendsto.comp
      ((hc.tendsto _).mono_left nhdsWithin_le_nhds)
  have ht : angular (secant y v 0) = vecMulVec (reflection y *ᵥ v) (reflection y *ᵥ v) -
      (1 / 3 : ℝ) • (1 : Tensor) := by
    rw [secant_zero hy, angular_smul (pow_pos hr 2), angular, hr', one_pow, inv_one, one_smul]
  rw [ht] at hlim
  apply hlim.congr'
  filter_upwards [near_antipodal hy v] with h hh
  have hm := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hh.1)
    (mul_pos (pow_pos (radius_pos (sub_ne_zero.mpr hh.2.1)) 2)
      (pow_pos (radius_pos (sub_ne_zero.mpr hh.2.2)) 2))
  change angular (secant y v h) = angular (inversion (h • v - y) - inversion (-(h • v) - y))
  rw [inversion_secant hv hh.2.1 hh.2.2, angular_smul hm]

end Geometry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
