module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Seed
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Window
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Pairing
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Norm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Trial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Positive signal from an actual exterior window. The relative dyadic
level is fixed first. The overlap and the exterior norm are computed on
the same sequence converging to a single primary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter MeasureTheory Synchronous
open QuantumFieldTheory.SpinField Critical Critical.Interaction Planar.Scaling Thermal
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Bond (State dipole)
open Bond.Single.Outer (seed seed_windows spin_cov)
open Bond.Stationary (spinLaw factor)
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall.Read.Word.Start (responseWindow response_norm_limit response_depends)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {s : ℕ} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {Δ : ℝ}

private theorem spin_average (G : ℝ → ℝ) (j : ℕ) :
    Infrared.covariance (spinLaw Q) G seed Infrared.Correlation.outer 1 (2^j) =
      factor Q^4 * Infrared.covariance Q G seed Infrared.Correlation.outer 1 (2^j) := by
  simp only [Infrared.covariance,spin_cov,← Finset.mul_sum,mul_div_assoc]

theorem response_exterior (ν : State) (hS : IsRawField S) (f : RealTest) (Δ : ℝ)
    (hs : 0 < s) (j : ℕ) :
    DependsOn (responseWindow ν hS f Δ hs j) (Bond.ball ((2:ℝ)^j*s) : Set Site)ᶜ := by
  apply response_depends hS hs
  intro x hx
  refine le_trans ?_ (Bond.mem_ball.mp hx).le
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (NonGaussian.Height.point x))).mpr
  intro k
  rw [Int.norm_eq_abs]
  exact NonGaussian.Height.Wave.abs_coord_le (NonGaussian.Height.point x) k

theorem response_exact (ν : State) (hS : IsRawField S) (f : RealTest) (Δ : ℝ)
    (hs : 0 < s) (j : ℕ) :
    E ν (window ν hS f hs * responseWindow ν hS f Δ hs j) =
      Infrared.covariance (law ν S (probeUnit ν S f) (reciprocal s hs))
        (fun t => t^(-2*Δ)) seed Infrared.Correlation.outer 1 (2^j) := by
  rw [← Infrared.integral_inner_outer ν hS]
  have he : (((2:ℝ)^j)^(-2*Δ))⁻¹ = ((2:ℝ)^j)^(2*Δ) := by
    rw [neg_mul,Real.rpow_neg (by positivity),inv_inv]
  simp only [E_apply,ContinuousMap.mul_apply,window,Infrared.inner,Real.one_rpow,
    Infrared.outer,he,responseWindow]

/-- Uniform in the dyadic multiplier on a tail, with no uniformity in the
primary law. The lattice threshold can depend on the multiplier. -/
theorem window_lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q) :
    ∃ c > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      c ≤ ((2:ℝ)^(11/4:ℝ))^j *
        Projection.dyadic ν u (fun i => window ν hS f (h.pos i)) i j := by
  let G := fun t : ℝ => t^(-2 * dimension f Q)
  let B : ℝ := 2^(11/4:ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos zero_lt_two _
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν Planar.Current.bounded_twist
  have hfac := pow_pos (Bond.Stationary.factor_pos (hg.unit hν hS hf hQ.1)) 4
  have hsc := (Equator.Rigid.Special.Radial.primary_dimension hν hS hf hQ).1
  obtain ⟨c,hc,hc'⟩ := Primary.window hν hS hf hQ seed_windows
  let M := ‖dipole Infrared.Correlation.outer (integrableWords_of_limit h.limit)‖ + 1
  have hM : 0 < M := lt_of_le_of_lt (norm_nonneg _) (lt_add_one _)
  refine ⟨c/2 / (factor Q^4*M),div_pos (half_pos hc) (mul_pos hfac hM),?_⟩
  filter_upwards [hc'] with j hj
  have hpow : ((2:ℝ)^j)^(11/4:ℝ) = B^j := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (j:ℝ),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [hpow,spin_average,← mul_assoc] at hj
  have ht := ((Infrared.tendsto_covariance h.limit G seed Infrared.Correlation.outer 1 (2^j)).const_mul
    (B^j * factor Q^4)).eventually_const_lt ((half_lt_self hc).trans_le hj)
  have hm := response_norm_limit hS h hsc j
  filter_upwards [ht,hm.eventually_le_const (lt_add_one _)] with i hi hnorm
  have hp := response_exterior ν hS f (dimension f Q) (h.pos i) j
  have hle := (Projection.E_le ν (window ν hS f (h.pos i)) _ hp).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  rw [response_exact] at hle
  rw [div_le_iff₀ (mul_pos hfac hM)]
  refine hi.le.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hle)
    (mul_pos (pow_pos hB j) hfac).le).trans_eq ?_)
  unfold Projection.dyadic B
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
end
