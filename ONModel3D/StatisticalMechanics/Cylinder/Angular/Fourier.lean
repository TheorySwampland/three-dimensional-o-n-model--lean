module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Phase
public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Gaussian

/-! Integrating the oscillatory covariance over a Gaussian frequency
gives a Gaussian in the difference of the two direction coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

open Stationary (pair)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {q : ℝ}

variable (L : ℕ+) (w : C(Spin N,ℝ)) (x : C(Spin N,H))

def angle (z : H) : C(Spin N,ℝ) :=
  ⟨fun s => ⟪x s,z⟫_ℝ, x.continuous.inner continuous_const⟩

def delta (u : Layer N L × Layer N L) := x (normal u.1) - x (normal u.2)

def factor (u : Layer N L × Layer N L) := radial L w u.1 * radial L w u.2

def integrand (q : ℝ) (z : H) (u : Layer N L × Layer N L) :=
  weight q (‖z‖^2) * (factor L w u * Real.cos ⟪delta L x u,z⟫_ℝ)

def cost (β : ℝ) (m : ℕ) (q : ℝ) :=
  ∫ u, factor L w u * Real.exp (-(‖delta L x u‖^2)/(2*q)) ∂pair N L β m

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem integrand_eq (β : ℝ) (m : ℕ) (q : ℝ) (z : H) :
    (∫ u, integrand L w x q z u ∂pair N L β m) =
      weight q (‖z‖^2) * correlation L β w (angle x z) m := by
  simp only [integrand,delta,factor,inner_sub_left,integral_const_mul,correlation,
    angle,ContinuousMap.coe_mk]

theorem integral_frequency (hq : 0 < q) (u : Layer N L × Layer N L) :
    (∫ z, integrand L w x q z u) =
      (volumeFactor H * q ^ (-((Module.finrank ℝ H : ℝ)/2))) *
        (factor L w u * Real.exp (-(‖delta L x u‖^2)/(2*q))) := by
  unfold integrand
  simp only [mul_left_comm _ (factor L w u),integral_const_mul]
  rw [transform hq]

theorem measurable_delta : Measurable (delta L x) :=
  (x.continuous.measurable.comp (Frame.measurable_normal.comp measurable_fst)).sub
    (x.continuous.measurable.comp (Frame.measurable_normal.comp measurable_snd))

theorem continuous_factor : Continuous (factor L w) :=
  ((radial L w).continuous.comp continuous_fst).mul
    ((radial L w).continuous.comp continuous_snd)

theorem factor_le (u : Layer N L × Layer N L) : ‖factor L w u‖ ≤ ‖w‖ * ‖w‖ := by
  rw [factor,norm_mul]
  exact mul_le_mul (radial_bound _ _) (radial_bound _ _) (norm_nonneg _) (norm_nonneg _)

theorem integrable_integrand (β : ℝ) (hm : 0 < m) (hq : 0 < q) :
    Integrable (Function.uncurry (integrand L w x q))
      (volume.prod (pair N L β m)) := by
  have := Stationary.pair_probability N L β hm
  let g (p : H × Layer N L × Layer N L) := factor L w p.2 *
    Real.cos ⟪delta L x p.2,p.1⟫_ℝ
  have hg : Measurable g := ((continuous_factor L w).measurable.comp measurable_snd).mul
    (Real.continuous_cos.measurable.comp
      (((measurable_delta L x).comp measurable_snd).inner measurable_fst))
  refine ((integrable_weight H hq).comp_fst (pair N L β m)).mul_bdd (c := ‖w‖ * ‖w‖)
    hg.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans
    (factor_le L w p.2)

theorem frequency_integrable (β : ℝ) (hm : 0 < m) (hq : 0 < q) :
    Integrable (fun z => weight q (‖z‖^2) * correlation L β w (angle x z) m) := by
  have := Stationary.pair_probability N L β hm
  refine (integrable_integrand L w x β hm hq).integral_prod_left.congr
    (ae_of_all _ fun z => ?_)
  exact integrand_eq L w x β m q z

theorem frequency_eq (β : ℝ) (hm : 0 < m) (hq : 0 < q) :
    (∫ z, weight q (‖z‖^2) * correlation L β w (angle x z) m) =
      (volumeFactor H * q ^ (-((Module.finrank ℝ H : ℝ)/2))) * cost L w x β m q := by
  have := Stationary.pair_probability N L β hm
  simp_rw [← integrand_eq L w x β m q]
  rw [integral_integral_swap (integrable_integrand L w x β hm hq)]
  simp_rw [integral_frequency L w x hq,integral_const_mul]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
