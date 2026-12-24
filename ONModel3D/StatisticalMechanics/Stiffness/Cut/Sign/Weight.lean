module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign.Associate
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Shape
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Law
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two-point functions of the signs between a small cube and a distant site.
They move with the environment, and their means decay faster than every power of
the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign

open MeasureTheory
open Mark (Axes)
open Color (amplitude shade cover)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Local (pairCovariance)
open scoped Classical

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Powers of the distance are absorbed by a stretched exponential. -/
theorem exists_pow_mul_exp_le {c : ℝ} (hc : 0 < c) (k : ℕ) : ∃ C : ℝ, ∀ d : ℝ, 0 ≤ d →
    (2 + d) ^ k * Real.exp (-(c * d ^ (1/4 : ℝ))) ≤ C := by
  refine ⟨2 ^ (k - 1) * (2 ^ k + (4 * k).factorial / c ^ (4 * k)), fun d hd => ?_⟩
  let t := c * d ^ (1/4 : ℝ)
  have ht : 0 ≤ t := mul_nonneg hc.le (Real.rpow_nonneg hd _)
  have he : t ^ (4 * k) = c ^ (4 * k) * d ^ k := by
    rw [mul_pow, pow_mul (d ^ (1/4 : ℝ)), ← Real.rpow_natCast (d ^ (1/4 : ℝ)) 4, ← Real.rpow_mul hd]
    norm_num
  have h1 : d ^ k ≤ (4 * k).factorial / c ^ (4 * k) * Real.exp t := by
    have h := Real.pow_div_factorial_le_exp t ht (4 * k)
    rw [he, div_le_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h2 : (2 + d) ^ k ≤ 2 ^ (k - 1) * (2 ^ k + d ^ k) := add_pow_le zero_le_two hd k
  have h3 : (2 : ℝ) ^ k ≤ 2 ^ k * Real.exp t :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp ht)
  have h4 : (2 + d) ^ k ≤ 2 ^ (k - 1) * (2 ^ k + (4 * k).factorial / c ^ (4 * k)) * Real.exp t := by
    refine h2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h4

theorem signCovariance_shift (hβ : 0 ≤ β) (p : SpinSpace N) (η : SpinConfiguration N)
    (x u y : Site) :
    Frozen.signCovariance β 0 (amplitude p fun z => η (x + z)) u y =
      Frozen.signCovariance β 0 (amplitude p η) (x + u) (x + y) := by
  have hJ : Frozen.movedBond x (Frozen.bond β (amplitude p η)) =
      Frozen.bond β (amplitude p fun z => η (x + z)) := by
    funext e
    simp only [Frozen.movedBond, Frozen.bond, amplitude, target, add_assoc]
  have h {F : (Site → Bool) → ℝ} (hF : Continuous F) :=
    Frozen.integral_state_move (Frozen.bond_nonneg hβ (Local.amplitude_nonneg p η))
      (Frozen.site 0 (amplitude p η)) x hF
  rw [hJ] at h
  have h1 := h (Frozen.continuous_sign u)
  have h2 := h (Frozen.continuous_sign y)
  have h3 := h ((Frozen.continuous_sign u).mul (Frozen.continuous_sign y))
  exact (congrArg₂ (· - ·) h3 (congrArg₂ (· * ·) h1 h2)).symm

/-- The two-point functions of both colours move with the environment. -/
theorem pairCovariance_shift (hβ : 0 ≤ β) (η : SpinConfiguration N) (x u y : Site) :
    pairCovariance β 0 E (fun z => η (x + z)) u y = pairCovariance β 0 E η (x + u) (x + y) :=
  congrArg₂ (· + ·) (signCovariance_shift hβ _ _ _ _ _) (signCovariance_shift hβ _ _ _ _ _)

theorem pairCovariance_comm (η : SpinConfiguration N) (x y : Site) :
    pairCovariance β 0 E η x y = pairCovariance β 0 E η y x :=
  congrArg₂ (· + ·) (Color.covariance_comm _ _ _ _ _) (Color.covariance_comm _ _ _ _ _)

theorem pairCovariance_cover (η : SpinConfiguration N) (x y : Site) :
    pairCovariance β 0 E (cover E η) x y = pairCovariance β 0 E η x y := by
  rw [pairCovariance, pairCovariance, (amplitude_cover E η).1, (amplitude_cover E η).2]

theorem pairCovariance_le (hβ : 0 ≤ β) (η : SpinConfiguration N) (x y : Site) :
    pairCovariance β 0 E η x y ≤ 2 := by
  have h (p : SpinSpace N) : Frozen.signCovariance β 0 (amplitude p η) x y ≤ 1 :=
    Color.covariance_le_one hβ le_rfl (Local.amplitude_nonneg p η) x y
  have := h E.p
  have := h E.q
  rw [pairCovariance]
  linarith

theorem measurable_pairCovariance (hβ : 0 ≤ β) (x y : Site) :
    Measurable fun η : SpinConfiguration N => pairCovariance β 0 E η x y := by
  have h {p : SpinSpace N} (hp : ‖p‖ = 1) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
      Measurable fun η : SpinConfiguration N =>
        ∫ ω, F ω ∂(Frozen.law β 0 (amplitude p η)).toMeasure :=
    Frozen.measurable_integral_state
      (fun η => Frozen.bond_nonneg hβ fun x => (amplitude_mem hp η x).1)
      (fun _ => ((measurable_amplitude p _).mul (measurable_amplitude p _)).const_mul _)
      (fun x => (measurable_amplitude p x).const_mul _) hF
  have hc {p : SpinSpace N} (hp : ‖p‖ = 1) :
      Measurable fun η : SpinConfiguration N => Frozen.signCovariance β 0 (amplitude p η) x y :=
    (h hp ((Frozen.continuous_sign x).mul (Frozen.continuous_sign y))).sub
      ((h hp (Frozen.continuous_sign x)).mul (h hp (Frozen.continuous_sign y)))
  exact (hc E.norm_p).add (hc E.norm_q)

/-- The two-point functions between the unit cube at `x` and `x + y`. -/
def nearby (β : ℝ) (E : Axes N) (x y : Site) (η : SpinConfiguration N) : ℝ :=
  ∑ u ∈ cell 0 1, pairCovariance β 0 E η (x + u) (x + y)

theorem nearby_shift (hβ : 0 ≤ β) (x y : Site) (η : SpinConfiguration N) :
    nearby β E 0 y (fun z => η (x + z)) = nearby β E x y η :=
  Finset.sum_congr rfl fun u _ => by rw [zero_add, zero_add, pairCovariance_shift hβ]

theorem nearby_nonneg (hβ : 0 ≤ β) (x y : Site) (η : SpinConfiguration N) :
    0 ≤ nearby β E x y η :=
  Finset.sum_nonneg fun _ _ => Local.pairCovariance_nonneg hβ E η _ _

theorem weight_le_dist {u y : Site} (hu : u ∈ cell 0 1) (x : Site) :
    Twist.weight y ≤ 2 + dist (x + u) (x + y) := by
  have h1 : ‖u‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have := mem_cell.mp hu i
    rw [Pi.zero_apply, sub_zero] at this
    rw [Int.norm_eq_abs]
    exact_mod_cast this
  have h2 : ‖y‖ ≤ ‖u‖ + dist u y := by
    have := norm_sub_norm_le y u
    rw [dist_comm, dist_eq_norm]
    linarith
  rw [dist_add_left, Twist.weight]
  linarith

/-- These two-point functions have rapidly decaying means over the environment. -/
theorem isRapid_nearby (hβ : 0 ≤ β) (hs : SignDecay β E ν) (x : Site) :
    IsRapid (shade E ν).toMeasure (nearby β E x) ((cell 0 1).card * 2) where
  measurable y := Finset.measurable_sum _ fun u _ => measurable_pairCovariance hβ _ _
  nonneg y η := nearby_nonneg hβ x y η
  le y η := (Finset.sum_le_card_nsmul _ _ 2 fun u _ => pairCovariance_le hβ η _ _).trans_eq
    (nsmul_eq_mul _ _)
  decay k := by
    obtain ⟨c, hc, C, hC⟩ := hs
    obtain ⟨C', hC'⟩ := exists_pow_mul_exp_le hc k
    have hC0 : 0 ≤ C := by
      have h := hC 0 0
      rw [dist_self, Real.zero_rpow (by norm_num), mul_zero, neg_zero, Real.exp_zero, mul_one] at h
      exact (integral_nonneg fun σ => Local.pairCovariance_nonneg hβ E σ 0 0).trans h
    refine ⟨∑ _u ∈ cell 0 1, C * C', fun y => ?_⟩
    have hi (u : Site) : Integrable (fun η => pairCovariance β 0 E η (x + u) (x + y))
        (shade E ν).toMeasure :=
      Integrable.of_bound (measurable_pairCovariance hβ _ _).aestronglyMeasurable 2
        (ae_of_all _ fun η => by
          rw [Real.norm_of_nonneg (Local.pairCovariance_nonneg hβ E η _ _)]
          exact pairCovariance_le hβ η _ _)
    simp only [nearby]
    rw [integral_finsetSum _ fun u _ => hi u, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [integral_shade (measurable_pairCovariance hβ _ _)]
    simp only [pairCovariance_cover]
    have h1 := hC (x + u) (x + y)
    have h2 := hC' (dist (x + u) (x + y)) dist_nonneg
    have h3 := pow_le_pow_left₀ (Twist.weight_pos y).le (weight_le_dist (y := y) hu x) k
    calc
      _ ≤ (2 + dist (x + u) (x + y)) ^ k *
          (C * Real.exp (-(c * dist (x + u) (x + y) ^ (1/4 : ℝ)))) :=
        mul_le_mul h3 h1 (integral_nonneg fun σ => Local.pairCovariance_nonneg hβ E σ _ _)
          (by positivity)
      _ = C * ((2 + dist (x + u) (x + y)) ^ k *
          Real.exp (-(c * dist (x + u) (x + y) ^ (1/4 : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC0

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign
end
