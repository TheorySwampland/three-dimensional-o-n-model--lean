module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Displacement
public import NonzeroQFT.RegularityBump
import NonzeroQFT.RegularityLebesgue
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Two unit bumps induce a mass-one kernel on the displacement ball of
twice the radius. As in NonzeroQFT.RegularityLebesgue, use differentiation
at Lebesgue points, here fixing each point before choosing either bump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {z : Point 2} {r : ℝ} {f g : RealTest}

private theorem integral_bump_displacement {C : Point 2 → ℝ} (hC : LocallyIntegrable C volume)
    (hf : IsUnitBumpAt f 0 r) (hg : IsUnitBumpAt g z r) :
    (∫ d, averaged f g d * C d) =
      ∫ p : Point 2 × Point 2, f p.1 * g p.2 * C (p.2 - p.1) := by
  have hi := integrable_displacement_prod hC f g hf.hasCompactSupport hg.hasCompactSupport
  refine Eq.trans ?_ ((integral_prod_symm _ hi).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with d
    rw [integral_mul_const, averaged]
  · simpa only [add_sub_cancel] using!
      ((measurePreserving_prod_sub volume volume).integral_comp
        (MeasurableEquiv.shearSubRight (Point 2)).measurableEmbedding
        (fun p => f p.1 * g (p.1 + p.2) * C p.2)).symm

private theorem mass_averaged_bump (hf : IsUnitBumpAt f 0 r) (hg : IsUnitBumpAt g z r) :
    (∫ d, averaged f g d) = 1 := by
  have h := integral_bump_displacement (locallyIntegrable_const (1 : ℝ)) hf hg
  simp only [mul_one] at h
  refine h.trans ((integral_prod_mul (μ := volume) (ν := volume) f g).trans ?_)
  rw [hf.mass, hg.mass, one_mul]

private theorem support_averaged_bump (hf : IsUnitBumpAt f 0 r) (hg : IsUnitBumpAt g z r) :
    Function.support (averaged f g) ⊆ Metric.closedBall z (2 * r) := by
  intro d hd
  by_contra h
  apply hd
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change f x * g (x + d) = 0
  by_cases hx : f x = 0
  · rw [hx, zero_mul]
  by_cases hy : g (x + d) = 0
  · rw [hy, mul_zero]
  exfalso
  apply h
  rw [Metric.mem_closedBall, two_mul]
  refine (dist_triangle d (x + d) z).trans (add_le_add ?_ (Metric.mem_closedBall.mp (hg.support hy)))
  rw [dist_comm, dist_eq_norm, add_sub_cancel_right, ← dist_zero_right]
  exact Metric.mem_closedBall.mp (hf.support hx)

private theorem bound_averaged_bump (hr : 0 < r)
    (hf : IsUnitBumpAt f 0 r) (hg : IsUnitBumpAt g z r)
    (hb : ∀ y, f y ≤ 8 / volume.real (Metric.closedBall (0 : Point 2) r)) (d : Point 2) :
    |averaged f g d| ≤ 64 / volume.real (Metric.closedBall z (2 * r)) := by
  have hv : volume.real (Metric.closedBall z (2 * r)) =
      8 * volume.real (Metric.closedBall (0 : Point 2) r) := by
    rw [Measure.addHaar_real_closedBall volume z (by positivity : 0 ≤ 2 * r),
      Measure.addHaar_real_closedBall volume 0 hr.le,
      show Module.finrank ℝ (Point 2) = 3 by simp [Point]]
    ring
  let K := 8 / volume.real (Metric.closedBall (0 : Point 2) r)
  have hi : Integrable (fun x : Point 2 => g (x + d)) :=
    (measurePreserving_add_right volume d).integrable_comp_of_integrable g.integrable
  have hn (x : Point 2) : 0 ≤ f x * g (x + d) := mul_nonneg (hf.nonneg _) (hg.nonneg _)
  rw [averaged, abs_of_nonneg (integral_nonneg hn)]
  calc
    _ ≤ ∫ x, K * g (x + d) := integral_mono_of_nonneg (ae_of_all _ hn) (hi.const_mul K)
      (ae_of_all _ fun x => mul_le_mul_of_nonneg_right (hb x) (hg.nonneg _))
    _ = K := by rw [integral_const_mul, integral_add_right_eq_self g d, hg.mass, mul_one]
    _ = _ := by
      rw [hv, div_mul_eq_div_div]
      unfold K
      norm_num

/-- One full-measure set works for all radii and all admissible pairs of profiles. -/
theorem ae_bump_limit {C : Point 2 → ℝ} (hC : LocallyIntegrable C volume) :
    ∀ᵐ z ∂volume, ∀ (r : ℕ → ℝ) (_ : ∀ n, 0 < r n), Tendsto r atTop (𝓝 0) →
      ∀ f g : ℕ → RealTest, (∀ n, IsUnitBumpAt (f n) 0 (r n)) →
        (∀ n, IsUnitBumpAt (g n) z (r n)) →
        (∀ n y, f n y ≤ 8 / volume.real (Metric.closedBall (0 : Point 2) (r n))) →
        Tendsto (fun n => ∫ p : Point 2 × Point 2, f n p.1 * g n p.2 * C (p.2 - p.1))
          atTop (𝓝 (C z)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hC]
    with z hz r hr hr0 f g hf hg hb
  have h2 : Tendsto (fun n => 2 * r n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => mul_pos two_pos (hr n)⟩
    simpa only [mul_zero] using hr0.const_mul 2
  have hm : Tendsto (fun n => ∫ d, averaged (f n) (g n) d) atTop (𝓝 1) :=
    tendsto_const_nhds.congr (fun n => (mass_averaged_bump (hf n) (hg n)).symm)
  have h := tendsto_integral_smul_of_tendsto_average_norm_sub
    (g := fun n => averaged (f n) (g n)) 64
    ((hz.comp (Besicovitch.tendsto_filterAt volume z)).comp h2)
    (Eventually.of_forall fun n => hC.integrableOn_isCompact (isCompact_closedBall z (2 * r n)))
    hm (Eventually.of_forall fun n => support_averaged_bump (hf n) (hg n))
    (Eventually.of_forall fun n => bound_averaged_bump (hr n) (hf n) (hg n) (hb n))
  exact h.congr fun n => integral_bump_displacement hC (hf n) (hg n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
