module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Oblique
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Identify
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Transfer
import ONModel3D.StatisticalMechanics.Stiffness.Color.Empty
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two finite windows of one coordinate with nonnegative weights. The mean of
their product is at most the mean of the free two-point functions, and the mean
square of the free side is at most the mean square of the product, since the
signs are positive states at frozen projections, continuity/stem.md section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory ProbabilityTheory PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Color (amplitude coordinate)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}
  {A B : Finset Site} {F G : Site → ℝ}

/-- The product of two windows of a coordinate. -/
def windows (p : SpinSpace N) (A B : Finset Site) (F G : Site → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, F x * G y * (coordinate p σ x * coordinate p σ y)

/-- The free two-point functions in two windows. -/
def tested (β : ℝ) (p : SpinSpace N) (A B : Finset Site) (F G : Site → ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, F x * G y * paired β p x y σ

theorem windows_eq (p : SpinSpace N) (A B : Finset Site) (F G : Site → ℝ)
    (σ : SpinConfiguration N) : windows p A B F G σ =
      (∑ x ∈ A, F x * coordinate p σ x) * ∑ y ∈ B, G y * coordinate p σ y := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem continuous_windows (p : SpinSpace N) (A B : Finset Site) (F G : Site → ℝ) :
    Continuous (windows p A B F G) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    (continuous_coordinate_pair p x y).const_mul _

theorem tested_nonneg (hβ : 0 ≤ β) (hp : ‖p‖ = 1) (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (σ : SpinConfiguration N) : 0 ≤ tested β p A B F G σ :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hF x) (hG y)) (paired_mem hβ hp x y σ).1

theorem measurable_tested (β : ℝ) (p : SpinSpace N) (A B : Finset Site) (F G : Site → ℝ) :
    Measurable (tested β p A B F G) :=
  Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (measurable_free_pair β p x y).const_mul _

theorem integrable_tested (hβ : 0 ≤ β) (hp : ‖p‖ = 1) (A B : Finset Site) (F G : Site → ℝ) :
    Integrable (tested β p A B F G) ν.toMeasure :=
  integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (integrable_paired hβ hp x y).const_mul _

/-- The free side at weights below one is at most the number of pairs times a common bound. -/
theorem tested_le_card (hβ : 0 ≤ β) (hp : ‖p‖ = 1) (hF : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (hG : ∀ x, G x ∈ Set.Icc (0:ℝ) 1) {σ : SpinConfiguration N} {t : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ B, paired β p x y σ ≤ t) :
    tested β p A B F G σ ≤ A.card * B.card * t := by
  have h1 : tested β p A B F G σ ≤ ∑ _x ∈ A, ∑ _y ∈ B, t :=
    Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
      (mul_le_of_le_one_left (paired_mem hβ hp x y σ).1
        ((mul_le_of_le_one_left (hG y).1 (hF x).2).trans (hG y).2)).trans (h x hx y hy)
  simpa [mul_assoc] using h1

/-- The mean of the product of two windows is at most the mean of the free side. -/
theorem integral_windows_le (hN : 2 ≤ N.val) (hβ : 0 < β) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hp : ‖p‖ = 1) (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) :
    ∫ σ, windows p A B F G σ ∂ν.toMeasure ≤ ∫ σ, tested β p A B F G σ ∂ν.toMeasure := by
  have h1 (x y : Site) : Integrable (fun σ => F x * G y * (coordinate p σ x * coordinate p σ y))
      ν.toMeasure := ((continuous_coordinate_pair p x y).const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have h2 (x y : Site) : Integrable (fun σ => F x * G y * paired β p x y σ) ν.toMeasure :=
    (integrable_paired hβ.le hp x y).const_mul _
  simp only [windows, tested]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => h1 x y,
    integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => h2 x y]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => h1 x y, integral_finsetSum _ fun y _ => h2 x y]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_pair_le_free hN hβ ht hg (unitSpin p hp) x y)
    (mul_nonneg (hF x) (hG y))

/-- The square of a mean is at most the mean of the square. -/
theorem sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) : (∫ ω, X ω ∂μ) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂μ := by
  have h := variance_nonneg X μ
  rw [variance_eq_sub hX] at h
  exact sub_nonneg.mp h

/-- The free side is at most the conditional mean of the product of the windows. -/
theorem tested_le (hβ : 0 ≤ β) (u : Spin N) (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (σ : SpinConfiguration N) : tested β u.val A B F G σ ≤
      ∫ ω, windows u.val A B F G (Frozen.paint u σ ω)
        ∂(Frozen.law β 0 (amplitude u.val σ)).toMeasure := by
  have ha := Color.amplitude_nonneg u.val σ
  have hc (x y : Site) : Integrable (fun ω : Site → Bool => F x * G y *
      (coordinate u.val (Frozen.paint u σ ω) x * coordinate u.val (Frozen.paint u σ ω) y))
        (Frozen.law β 0 (amplitude u.val σ)).toMeasure := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact ((continuous_coordinate_pair u.val x y).comp ((Frozen.continuous_paint u).comp
      (continuous_const.prodMk continuous_id))).const_mul _
  simp only [windows]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hc x y]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hc x y]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hF x) (hG y))
  have h1 := mul_le_mul_of_nonneg_left (free_le_correlation hβ ha x y) (mul_nonneg (ha x) (ha y))
  refine h1.trans_eq ?_
  simp only [Color.coordinate_paint, Color.tinted, Color.correlation, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)

/-- The mean square of the free side is at most the mean square of the product. -/
theorem integral_tested_sq_le {e : Spin N} (hβ : 0 < β) (hν : Frozen.IsSelectedState β e 0 ν)
    (u : Spin N) (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) :
    ∫ σ, tested β u.val A B F G σ ^ 2 ∂ν.toMeasure ≤
      ∫ σ, windows u.val A B F G σ ^ 2 ∂ν.toMeasure := by
  have hW := continuous_windows u.val A B F G
  have hW2 : Continuous fun σ => windows u.val A B F G σ ^ 2 := hW.pow 2
  have hn := norm_eq_of_mem_sphere u
  have hi := Frozen.integrable_reading u hβ.le e 0 ν hW2
  simp only [Frozen.integral_frozenLaw u β e 0 _ hW2] at hi
  rw [hν.integral_frozen hβ u hu hW2]
  refine integral_mono_of_nonneg (ae_of_all _ fun σ => sq_nonneg _) hi
    (ae_of_all _ fun σ => ?_)
  have h1 : Continuous fun ω : Site → Bool => windows u.val A B F G (Frozen.paint u σ ω) :=
    hW.comp ((Frozen.continuous_paint u).comp (continuous_const.prodMk continuous_id))
  have h2 := tested_le (A := A) (B := B) hβ.le u hF hG σ
  have h3 := sq_integral_le (μ := (Frozen.law β 0 (amplitude u.val σ)).toMeasure)
    (h1.memLp_of_hasCompactSupport (.of_compactSpace _))
  rw [← zero_mul ⟪e.val, u.val⟫_ℝ] at h2 h3
  exact (pow_le_pow_left₀ (tested_nonneg hβ.le hn hF hG σ) h2 2).trans h3

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
