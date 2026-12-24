module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope.Smooth
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign.Associate
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Curvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds of the slopes that hold in every region, and their convergence to the
slope in infinite volume at every environment. Away from the sites that the
function reads, a slope is bounded by truncated two-point functions of the
infinite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope

open Filter MeasureTheory
open Local (Reads Tables pairLaw pairCovariance star reads_score single)
open Mark (Axes)
open Color (amplitude paint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace Topology

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {A B : Finset Site} {v : Option (Finset Site)}
  {H : SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ}
  {η : SpinConfiguration N} {x : Site} {K L : ℝ}

theorem abs_score_le (hβ : 0 ≤ β) (E : Axes N) (v : Option (Finset Site)) (x : Site)
    (η : SpinConfiguration N) (p : Tables) : |Local.score β 0 E v x η p| ≤ 12 * β := by
  refine (Local.abs_score_le hβ le_rfl E v x η p).trans_eq ?_
  ring

theorem abs_integral_le {μ : Measure Tables} [IsProbabilityMeasure μ] {f : Tables → ℝ}
    (hK : ∀ p, |f p| ≤ K) : |∫ p, f p ∂μ| ≤ K := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f) (ae_of_all _ hK)

/-- The covariance with the score decays with the distance to the sites read by `H`. -/
theorem abs_boxCov_le (hβ : 0 ≤ β) (hH : DependsOn H (B : Set Site)) (hK : ∀ σ, |H σ| ≤ K)
    (v : Option (Finset Site)) (x : Site) (η : SpinConfiguration N) : |boxCov β E H v x η| ≤
      K * (12 * β) * ∑ y ∈ B, ∑ z ∈ star x, pairCovariance β 0 E η y z :=
  Sign.abs_pair_cov_le hβ le_rfl v (reads_paint hH η) (fun _ => hK _) (reads_score β 0 E v x η)
    (abs_score_le hβ E v x η)

theorem abs_boxSlope_le (hβ : 0 ≤ β) (hK : ∀ σ, |H σ| ≤ K) (hL : ∀ σ, |D x σ| ≤ L)
    (v : Option (Finset Site)) (η : SpinConfiguration N) :
    |boxSlope β E H D v x η| ≤ L + 2 * (K * (12 * β)) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK η)
  have h1 : |∫ p, sign (p.1 x) * sign (p.2 x) * D x (paint E p.1 p.2 η) ∂pairLaw β 0 E v η| ≤ L :=
    abs_integral_le fun p => by
      rw [abs_mul, abs_mul, Frozen.sign_abs, Frozen.sign_abs, one_mul, one_mul]
      exact hL _
  have h2 : |∫ p, H (paint E p.1 p.2 η) * Local.score β 0 E v x η p ∂pairLaw β 0 E v η| ≤
      K * (12 * β) := abs_integral_le fun p => by
    rw [abs_mul]
    exact mul_le_mul (hK _) (abs_score_le hβ E v x η p) (abs_nonneg _) hK0
  have h3 : |(∫ p, H (paint E p.1 p.2 η) ∂pairLaw β 0 E v η) *
      ∫ p, Local.score β 0 E v x η p ∂pairLaw β 0 E v η| ≤ K * (12 * β) := by
    rw [abs_mul]
    exact mul_le_mul (abs_integral_le fun p => hK _)
      (abs_integral_le (abs_score_le hβ E v x η)) (abs_nonneg _) hK0
  refine (abs_add_le _ _).trans ?_
  have h4 := (abs_sub (∫ p, H (paint E p.1 p.2 η) * Local.score β 0 E v x η p ∂pairLaw β 0 E v η)
    _).trans (add_le_add h2 h3)
  linarith only [h1, h4, show |boxCov β E H v x η| ≤ K * (12 * β) + K * (12 * β) from h4]

/-- Means of local functions converge to the mean in infinite volume. -/
theorem tendsto_pair (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (η : SpinConfiguration N) {f : Tables → ℝ}
    (hf : Reads A f) : Tendsto (fun Λ => ∫ p, f p ∂pairLaw β s E (some Λ) η) atTop
      (𝓝 (∫ p, f p ∂pairLaw β s E none η)) := by
  simp only [fun v => hf.integral_eq (pairLaw β s E v η), Local.real_values]
  exact tendsto_finsetSum _ fun c _ => tendsto_const_nhds.mul
    ((Local.tendsto_single hβ (Local.amplitude_nonneg _ _) s (Local.continuous_matching c.1)).mul
      (Local.tendsto_single hβ (Local.amplitude_nonneg _ _) s (Local.continuous_matching c.2)))

/-- At an inner site the score does not see the region. -/
theorem score_in {Λ : Finset Site} (hx : x ∈ Λ) (η : SpinConfiguration N) :
    Local.score β 0 E (some Λ) x η = Local.score β 0 E none x η := by
  funext p
  have h1 : Local.Free (some Λ) x := (Local.free_some Λ x).mpr hx
  simp only [Local.score, Local.tension, h1, Local.free_none, true_or, ite_true]

theorem tendsto_boxSlope (hβ : 0 ≤ β) (hH : DependsOn H (B : Set Site))
    (hD : DependsOn (D x) (B : Set Site)) (η : SpinConfiguration N) :
    Tendsto (fun Λ => boxSlope β E H D (some Λ) x η) atTop (𝓝 (boxSlope β E H D none x η)) := by
  have h := (tendsto_pair hβ 0 E η (reads_turn (E := E) hD η)).add
    ((tendsto_pair hβ 0 E η (reads_product (β := β) (E := E) hH none x η)).sub
      ((tendsto_pair hβ 0 E η (reads_paint (E := E) hH η)).mul
        (tendsto_pair hβ 0 E η (reads_score β 0 E none x η))))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop {x}] with Λ hΛ
  rw [boxSlope, boxCov, score_in (hΛ (Finset.mem_singleton_self x))]

theorem tendsto_boxMean (hβ : 0 ≤ β) (hH : DependsOn H (B : Set Site)) (η : SpinConfiguration N) :
    Tendsto (fun Λ => boxMean β E H (some Λ) η) atTop (𝓝 (boxMean β E H none η)) :=
  tendsto_pair hβ 0 E η (reads_paint hH η)

theorem abs_boxMean_le (hK : ∀ σ, |H σ| ≤ K) (v : Option (Finset Site)) (η : SpinConfiguration N) :
    |boxMean β E H v η| ≤ K := abs_integral_le fun _ => hK _

theorem measurable_boxMean (hβ : 0 ≤ β) (cH : Continuous H) (hH : DependsOn H (B : Set Site))
    (v : Option (Finset Site)) : Measurable (boxMean β E H v) :=
  Local.measurable_pair hβ 0 E v (reads_paint hH) fun p =>
    (cH.comp (continuous_paint_fixed E p)).measurable

theorem measurable_boxSlope (hβ : 0 ≤ β) (cH : Continuous H) (hH : DependsOn H (B : Set Site))
    (cD : Continuous (D x)) (hD : DependsOn (D x) (B : Set Site)) (v : Option (Finset Site)) :
    Measurable (boxSlope β E H D v x) := by
  have h1 (p : Tables) := (cH.comp (continuous_paint_fixed E p)).measurable
  have h2 (p : Tables) := (cD.comp (continuous_paint_fixed E p)).measurable
  exact (Local.measurable_pair hβ 0 E v (reads_turn hD) fun p => (h2 p).const_mul _).add
    ((Local.measurable_pair hβ 0 E v (reads_product hH v x) fun p =>
      (h1 p).mul (Local.measurable_score β 0 E v x p)).sub
        ((Local.measurable_pair hβ 0 E v (reads_paint hH) h1).mul
          (Local.measurable_pair hβ 0 E v (reads_score β 0 E v x) (Local.measurable_score β 0 E v x))))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope
end
