module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.InsertionRow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! A box-normalized lattice comparison implies inverse-distance
decay on the positive axis in any constant field unit. Applying it
at arbitrarily large physical distances bounds the power exponent
without a scaling hypothesis on higher moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Critical.Rotation (probes probes_bump radius_tendsto)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {C c Δ : ℝ}

theorem window_smul (hw : WindowEstimate μ 0 C) (r : ℝ) :
    WindowEstimate (μ.map (fun ω => r • ω)) 0 (r ^ 2 * C) := by
  intro f g hf hg hm hn t ht hsep
  have he : windowPair (μ.map (fun ω => r • ω)) 0 f g = r ^ 2 * windowPair μ 0 f g := by
    simpa only [windowPair,mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
      using mixedMoment_map_smul μ r ![componentTest 0 f,componentTest 0 g]
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw _ _ hf hg hm hn t ht hsep) (sq_nonneg r)

private theorem axis_bound (hw : WindowEstimate μ 0 C) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M K) {t : ℝ} (ht : 0 < t) :
    pair K (axisPoint t) 0 ≤ C * ((t / 2)⁻¹ ^ 3 + (t / 2)⁻¹) := by
  let x : Config 2 2 := ![axisPoint t,0]
  have hi : Function.Injective x := Matrix.injective_pair_iff_ne.mpr (axis_ne ht)
  have hu : t ≤ dist (x 0) (x 1) := by
    have h := dist_le_pi_dist (x 0) (x 1) (0 : Fin 3)
    simpa [x,axisPoint,Real.dist_eq,abs_of_pos ht] using h
  have hlim := FirstZero.Ball.word_limit hm hk ![0,0] hi radius_tendsto (probes_bump x)
  refine le_of_tendsto hlim ?_
  filter_upwards [radius_tendsto.eventually_le_const
    (show 0 < t/4 by positivity)] with j hj
  have hb (i) := probes_bump x j i
  have hs (u v : Point 2) (hu' : probes x j 0 u ≠ 0) (hv' : probes x j 1 v ≠ 0) :
      t/2 ≤ dist u v := by
    have h₁ := Metric.mem_closedBall.mp ((hb 0).support hu')
    have h₂ := Metric.mem_closedBall.mp ((hb 1).support hv')
    rw [dist_comm u] at h₁
    linarith only [hu,h₁,h₂,hj,dist_triangle (x 0) u (x 1),dist_triangle u v (x 1)]
  simpa only [FirstZero.Ball.RealWord,mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,windowPair] using!
    hw _ _ (hb 0).nonneg (hb 1).nonneg (hb 0).mass (hb 1).mass _ (half_pos ht) hs

theorem coarse_of_pair (hw : WindowEstimate μ 0 C) (hC : 0 ≤ C) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M K) (hc : 0 < c)
    (hp : ∀ x y : Point 2, x ≠ y → pair K x y = c * Collision.powerKernel Δ x y) :
    1/2 ≤ Δ := by
  by_contra! he
  have ht : Tendsto (fun t : ℝ => t ^ (-2*Δ+1)) atTop atTop :=
    tendsto_rpow_atTop (by linarith only [he])
  obtain ⟨t,hu,hb⟩ := ((ht.eventually (eventually_gt_atTop (4*C/c))).and
    (eventually_ge_atTop 2)).exists
  have ht₀ : 0 < t := by linarith only [hb]
  have hr : radius (axisPoint t - 0) = t := by
    simp [radius,axisPoint,Pi.single_apply,Real.sqrt_sq ht₀.le]
  have hl := axis_bound hw hm hk ht₀
  rw [hp _ _ (axis_ne ht₀),Collision.powerKernel,hr] at hl
  have hv : (t / 2)⁻¹ ^ 3 ≤ (t / 2)⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith only [hb])) (by decide)
  refine hu.not_ge ((le_div_iff₀ hc).mpr ?_)
  rw [Real.rpow_add ht₀,Real.rpow_one,mul_comm _ c,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (hl.trans (mul_le_mul_of_nonneg_left (add_le_add_left hv _) hC)) ht₀.le).trans_eq ?_
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb
