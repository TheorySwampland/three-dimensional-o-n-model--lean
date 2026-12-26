module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import NonzeroQFT.RegularityMoment
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Identify the separated two-point function by moving unit-mass tests.
The two tests rotate and translate together. Each normalized dilation
contributes the field weight after the volume factor cancels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Critical.Interaction NonGaussian.Harmonic Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (productTest productTest_apply moment_product radius_tendsto)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM rotationRealTestCLM_apply IsUnitBumpAt
    shiftProbe shiftProbe_apply unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

namespace Radial

variable {K : Point 2 → Point 2 → ℝ}

private def bump (x : Point 2) (j : ℕ) : RealTest :=
  unitBumpTest x (Rotation.radius j) (Rotation.radius_pos j)

private theorem bump_at (x : Point 2) (j : ℕ) :
    IsUnitBumpAt (bump x j) x (Rotation.radius j) :=
  isUnitBumpAt_unitBumpTest _ _ _

private theorem pair_motion (h : Input ν S z μ Δ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.transpose * Q = 1) (y : Point 2) (f g : RealTest) :
    pair μ (shiftProbe y (rotationRealTestCLM Q hQ f))
      (shiftProbe y (rotationRealTestCLM Q hQ g)) = pair μ f g := by
  obtain ⟨M, W, hm, hos, _⟩ := h.reconstructs
  have he := hos.euclidean 2 (fun _ => 0) Q (-Q.mulVec y) hQ
    (productTest ![f, g]) (productTest ![shiftProbe y (rotationRealTestCLM Q hQ f),
      shiftProbe y (rotationRealTestCLM Q hQ g)]) (by
        intro x
        simp only [productTest_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          shiftProbe_apply, rotationRealTestCLM_apply, Matrix.mulVec_sub, ← sub_eq_add_neg])
  rw [moment_product hm, moment_product hm] at he
  simp only [mixedMoment, Fin.prod_univ_two] at he
  exact congrArg (2 * ·) (Complex.ofReal_injective he)

/-- A rigid motion takes a pair to the displacement from the origin
in the rotated coordinates. The point readings need no canonical profile. -/
theorem motion (h : Input ν S z μ Δ) (hk : PairLimit μ K) {x y : Point 2} (hxy : x ≠ y)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose * Q = 1) :
    K x y = K (Q.mulVec (x - y)) 0 := by
  let T := rotationPointEquiv Q hQ
  have hn : Q.mulVec (x - y) ≠ 0 :=
    (map_ne_zero_iff T T.injective).mpr (sub_ne_zero.mpr hxy)
  let move (f : RealTest) := shiftProbe y (rotationRealTestCLM Q hQ f)
  let C := ‖T.symm.toContinuousLinearMap‖
  have hr : Tendsto (fun j => C * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using radius_tendsto.const_mul C
  have hf (w : Point 2) (j : ℕ) :
      IsUnitBumpAt (move (bump (Q.mulVec (w - y)) j)) w (C * Rotation.radius j) := by
    simpa only [sub_add_cancel] using (Magnetic.rotated hQ (bump_at (Q.mulVec (w - y)) j)).shift y
  have hg (j) : IsUnitBumpAt (move (bump 0 j)) y (C * Rotation.radius j) := by
    simpa only [sub_self, Matrix.mulVec_zero] using hf y j
  refine tendsto_nhds_unique_of_eventuallyEq (hk _ _ hxy _ _ _ hr (hf x) hg)
    (hk _ _ hn _ _ _ radius_tendsto (bump_at _) (bump_at _)) ?_
  exact Eventually.of_forall fun _ => pair_motion h hQ y _ _

/-- Pull back a density, retaining unit mass. -/
def density (r : Spacing) (f : RealTest) : RealTest := r.val ^ 3 • Dilation.probe r f

theorem density_bump (r : Spacing) {f : RealTest} {x : Point 2} {δ : ℝ}
    (hf : IsUnitBumpAt f (r.val • x) δ) : IsUnitBumpAt (density r f) x (r.val⁻¹ * δ) := by
  have he (y : Point 2) : density r f y = r.val ^ 3 * f (r.val • y) := rfl
  refine ⟨fun y => (he y).ge.trans' (mul_nonneg (pow_nonneg r.property.le _) (hf.nonneg _)), ?_, ?_⟩
  · have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    simp_rw [he]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f r.val (hR := r.property.le),
      hd, hf.mass, smul_eq_mul, mul_one, mul_inv_cancel₀ (pow_ne_zero _ r.property.ne')]
  · intro y hy
    have hmem : r.val • y ∈ Function.support ⇑f :=
      fun hz => hy (by rw [he, hz, mul_zero])
    have h := Metric.mem_closedBall.mp (hf.support hmem)
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg r.property.le] at h
    rwa [Metric.mem_closedBall, dist_eq_norm, le_inv_mul_iff₀ r.property]

private theorem window_map (T : Field 2 → Field 2) (hT : Continuous T) (f g : RealTest) :
    windowPair (μ.map T) 0 f g =
      ∫ ω, T ω (componentTest 0 f) * T ω (componentTest 0 g) ∂μ.toMeasure := by
  have hc : Continuous (fun ω : Field 2 => ω (componentTest 0 f) * ω (componentTest 0 g)) :=
    (continuous_eval_const _).mul (continuous_eval_const _)
  exact integral_map hT.measurable.aemeasurable hc.aestronglyMeasurable

theorem pair_density (hs : Scales μ Δ) (r : Spacing) (f g : RealTest) :
    pair μ (density r f) (density r g) = r.val ^ (2 * Δ) * pair μ f g := by
  have hT : Continuous (fun ω : Field 2 => ω.comp (Dilation.pull r)) :=
    ((Dilation.pull r).precomp ℝ).continuous
  have hmap : μ.map (fun ω => ω.comp (Dilation.pull r)) =
      μ.map (fun ω => r.val ^ (Δ - 3) • ω) := hs r
  have htest (u : RealTest) :
      componentTest (N := 2) 0 (density r u) = r.val ^ 3 • Dilation.pull r (componentTest 0 u) :=
    (SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).map_smul
      (r.val ^ 3) (Dilation.probe r u)
  have he : windowPair μ 0 (density r f) (density r g) = (r.val ^ 3) ^ 2 *
      windowPair (μ.map (fun ω => ω.comp (Dilation.pull r))) 0 f g := by
    rw [window_map _ hT, windowPair, htest, htest, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
    ring
  have hr : r.val ^ 3 * r.val ^ (Δ - 3) = r.val ^ Δ := by
    rw [← Real.rpow_natCast r.val 3, ← Real.rpow_add r.property]
    norm_num
  rw [pair, he, hmap, window_map _ (continuous_const_smul _), pair, windowPair]
  simp only [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [smul_apply, smul_eq_mul]
  rw [two_mul Δ, Real.rpow_add r.property, ← hr]
  ring

theorem homogeneous (hs : Scales μ Δ) (hk : PairLimit μ K) (r : Spacing)
    {x : Point 2} (hx : x ≠ 0) : K (r.val • x) 0 = K x 0 * r.val ^ (-2 * Δ) := by
  have hn := smul_ne_zero r.property.ne' hx
  have hr : Tendsto (fun j => r.val⁻¹ * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using radius_tendsto.const_mul r.val⁻¹
  have hg (j) : IsUnitBumpAt (density r (bump 0 j)) 0 (r.val⁻¹ * Rotation.radius j) :=
    density_bump r (by rw [smul_zero]; exact bump_at _ _)
  have hlim := (hk _ _ hn _ _ _ radius_tendsto (bump_at _) (bump_at _)).const_mul (r.val ^ (2 * Δ))
  have he : K x 0 = r.val ^ (2 * Δ) * K (r.val • x) 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      (hk _ _ hx _ _ _ hr (fun j => density_bump r (bump_at _ j)) hg)
      hlim (Eventually.of_forall fun j => pair_density hs r _ _)
  rw [he, neg_mul, Real.rpow_neg r.property.le, mul_comm _ (K _ _),
    mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos r.property _).ne', mul_one]

end Radial

/-- Rigid motions and the dilation of the full law determine a single
coefficient for the kernel on all separated pairs. -/
theorem Input.radial (h : Input ν S z μ Δ) {K : Point 2 → Point 2 → ℝ} (hk : PairLimit μ K) :
    ∃ c : ℝ, ∀ x y : Point 2, x ≠ y → K x y = c * powerKernel Δ x y := by
  refine ⟨K (Pair.axisPoint 1) 0, fun x y hxy => ?_⟩
  obtain ⟨Q, hQ, ha⟩ := Magnetic.axis (x - y)
  let r : Spacing := ⟨Magnetic.length (x - y), Magnetic.length_pos (sub_ne_zero.mpr hxy)⟩
  have he : Pair.axisPoint r.val = r.val • Pair.axisPoint 1 := by
    funext i
    by_cases hi : i = 0 <;> simp [Pair.axisPoint, hi]
  have hn : Pair.axisPoint 1 ≠ 0 := by
    intro hu
    simpa [Pair.axisPoint] using congrFun hu 0
  rw [Radial.motion h hk hxy hQ, ha, powerKernel, radius_eq_length]
  exact (congrArg (fun w => K w 0) he).trans (Radial.homogeneous h.scales hk r hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
