module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Lift
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Shape
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Square norms over the environment. The square norm of the conditional norm
of a function of the spins is its square norm in the state, and a covariance over
the signs is bounded by the conditional norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory ProbabilityTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open Color (cover shade amplitude paint Disintegrates)
open Directional (adjacent card_adjacent)
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f : SpinConfiguration N → ℝ} {η : SpinConfiguration N}

/-- The square norm of a real function through the integral of its square. -/
theorem eLpNorm_two {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : MemLp g 2 μ) : eLpNorm g 2 μ = ENNReal.ofReal √(∫ x, g x ^ 2 ∂μ) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp

/-- The conditional square norm given the environment. -/
def root (β : ℝ) (E : Axes N) (f : SpinConfiguration N → ℝ) (η : SpinConfiguration N) : ℝ :=
  √(∫ ω, lift E f η ω ^ 2 ∂signLaw β E η)

theorem root_nonneg (f : SpinConfiguration N → ℝ) (η : SpinConfiguration N) : 0 ≤ root β E f η :=
  Real.sqrt_nonneg _

theorem exists_abs_le (hf : Continuous f) : ∃ B, ∀ σ, |f σ| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B, fun σ => hB σ trivial⟩

theorem root_le {B : ℝ} (hB : ∀ σ, |f σ| ≤ B) (η : SpinConfiguration N) : root β E f η ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB η)
  refine Real.sqrt_le_iff.mpr ⟨hB0, ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const (B^2))
    (ae_of_all _ fun ω => sq_le_sq' (abs_le.mp (hB _)).1 (abs_le.mp (hB _)).2)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

theorem measurable_root (hβ : 0 ≤ β) (hf : Continuous f) : Measurable (root β E f) :=
  (measurable_integral_signs hβ ((continuous_lift hf).pow 2).measurable).sqrt

theorem memLp_root (hβ : 0 ≤ β) (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp (root β E f) p (shade E ν).toMeasure := by
  obtain ⟨B, hB⟩ := exists_abs_le hf
  refine MemLp.of_bound (measurable_root hβ hf).aestronglyMeasurable B (ae_of_all _ fun η => ?_)
  rw [Real.norm_of_nonneg (root_nonneg f η)]
  exact root_le hB η

theorem eLpNorm_root (hβ : 0 ≤ β) (hd : Disintegrates β 0 E ν) (hf : Continuous f) :
    eLpNorm (root β E f) 2 (shade E ν).toMeasure = ENNReal.ofReal √(∫ σ, f σ ^ 2 ∂ν.toMeasure) := by
  have h := integral_disintegrate hβ hd (f := fun σ => f σ ^ 2) (hf.pow 2)
  rw [eLpNorm_two (memLp_root hβ hf 2), ← h]
  refine congrArg (fun t => ENNReal.ofReal √t) (integral_congr_ae (ae_of_all _ fun η => ?_))
  exact Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)

/-- A mean of a product with a bounded function of the signs. -/
theorem abs_integral_mul_le (hf : Continuous f) {g : Signs → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ ω, |g ω| ≤ B) (η : SpinConfiguration N) :
    |∫ ω, lift E f η ω * g ω ∂signLaw β E η| ≤ B * root β E f η := by
  let P := signLaw β E η
  have hc := continuous_lift_right (E := E) hf η
  have h2 : MemLp (fun ω => |lift E f η ω|) 2 P :=
    (memLp_two_iff_integrable_sq hc.abs.aestronglyMeasurable).mpr (integrable_signs (hc.abs.pow 2) η)
  have h1 : ∫ ω, |lift E f η ω| ∂P ≤ root β E f η := by
    refine Real.le_sqrt_of_sq_le ?_
    have hv := variance_nonneg (fun ω => |lift E f η ω|) P
    rw [variance_eq_sub h2] at hv
    have he : P[(fun ω => |lift E f η ω|) ^ 2] = ∫ ω, lift E f η ω ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => sq_abs _)
    rw [he] at hv
    linarith only [hv]
  have h3 : |∫ ω, lift E f η ω * g ω ∂P| ≤ ∫ ω, ‖lift E f η ω * g ω‖ ∂P := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  refine h3.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h1 hB))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _)
    ((integrable_signs hc.abs η).const_mul B) (ae_of_all _ fun ω => ?_)
  change |lift E f η ω * g ω| ≤ B * |lift E f η ω|
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg ω) (abs_nonneg _)

theorem abs_integral_lift_le (hf : Continuous f) (η : SpinConfiguration N) :
    |∫ ω, lift E f η ω ∂signLaw β E η| ≤ root β E f η := by
  simpa using abs_integral_mul_le (β := β) (E := E) hf zero_le_one (g := fun _ => 1) (by simp) η

/-- The covariance with a bounded function of the signs. -/
theorem abs_signCov_lift_le (hf : Continuous f) {g : Signs → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ ω, |g ω| ≤ B) (η : SpinConfiguration N) :
    |signCov β E η (lift E f η) g| ≤ 2 * B * root β E f η := by
  have h1 := abs_integral_mul_le (β := β) (E := E) hf hB hg η
  have h2 := abs_integral_lift_le (β := β) (E := E) hf η
  have h3 : |∫ ω, g ω ∂signLaw β E η| ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := signLaw β E η) (f := g) (ae_of_all _ hg)
    simpa using h
  have h4 : |(∫ ω, lift E f η ω ∂signLaw β E η) * ∫ ω, g ω ∂signLaw β E η| ≤
      root β E f η * B := by
    rw [abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) (root_nonneg _ _)
  refine (abs_sub _ _).trans ?_
  linarith only [h1, h4]

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

theorem abs_score_le (hβ : 0 ≤ β) (x : Site) (η : SpinConfiguration N) (ω : Signs) :
    |score β E x η ω| ≤ 12 * β := by
  have ha {p : SpinSpace N} (hp : ‖p‖ = 1) (y : Site) : |amplitude p η y| ≤ 1 := by
    rw [abs_of_nonneg (amplitude_mem hp η y).1]
    exact (amplitude_mem hp η y).2
  have hm {a b c d : ℝ} (h1 : |a| ≤ 1) (h2 : |b| ≤ 1) (h3 : |c| = 1) (h4 : |d| = 1) :
      |a * b * (c * d)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, h3, h4, one_mul, mul_one]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [score, abs_mul, abs_of_nonneg hβ, mul_comm 12]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 2 fun y _ => ?_).trans ?_)) hβ
  · refine (abs_sub _ _).trans ?_
    have h1 := hm (ha E.norm_p x) (ha E.norm_q y) (abs_sign (ω.2 x)) (abs_sign (ω.2 y))
    have h2 := hm (ha E.norm_q x) (ha E.norm_p y) (abs_sign (ω.1 x)) (abs_sign (ω.1 y))
    linarith only [h1, h2]
  · rw [nsmul_eq_mul]
    have h : ((adjacent x).card : ℝ) ≤ 6 := by exact_mod_cast card_adjacent x
    linarith only [h]

theorem readsSigns_score (x : Site) (η : SpinConfiguration N) :
    ReadsSigns (score β E x η) (cell x 1) := fun ω ζ h => by
  have hx := self_mem_cell x 1
  refine congrArg (β * ·) (Finset.sum_congr rfl fun y hy => ?_)
  have hc := h y (mem_cell_of_adjacent hy)
  rw [(h x hx).1, (h x hx).2, hc.1, hc.2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
