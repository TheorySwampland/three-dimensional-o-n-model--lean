module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Lift
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Quench
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Input
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ExponentialCurrent
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.CurrentMoment
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Unit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The moments of the weighted sums of the conditional means of the currents. The
exponential bound for the currents passes to the conditional means by the
convexity of the powers, continuity/scalar-variance/shell.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color
open Mark (Axes)
open Cut (lift signLaw quench_eq integrable_signs continuous_lift_right)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The generator of the rotation from the first to the second axis. -/
def whirl (E : Axes N) : SpinSpace N →L[ℝ] SpinSpace N :=
  planeRotation (Local.axisP E) (Local.axisQ E)

/-- The weighted sum of the currents. -/
def surge (β : ℝ) (E : Axes N) (P : Finset LatticeBond) (b : LatticeBond → ℝ)
    (σ : SpinConfiguration N) : ℝ := ∑ e ∈ P, b e * current β (whirl E) e.2 e.1 σ

theorem current_eq (β : ℝ) (E : Axes N) (e : LatticeBond) (σ : SpinConfiguration N) :
    current β (whirl E) e.2 e.1 σ =
      β * (coordinate E.p σ e.1 * coordinate E.q σ (target e)) -
        β * (coordinate E.p σ (target e) * coordinate E.q σ e.1) := by
  have h : whirl E (σ e.1).val = ⟪E.p, (σ e.1).val⟫_ℝ • E.q - ⟪E.q, (σ e.1).val⟫_ℝ • E.p := rfl
  rw [current, h, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  change β * (⟪E.p, (σ e.1).val⟫_ℝ * ⟪E.q, (σ (target e)).val⟫_ℝ -
    ⟪E.q, (σ e.1).val⟫_ℝ * ⟪E.p, (σ (target e)).val⟫_ℝ) =
      β * (⟪E.p, (σ e.1).val⟫_ℝ * ⟪E.q, (σ (target e)).val⟫_ℝ) -
        β * (⟪E.p, (σ (target e)).val⟫_ℝ * ⟪E.q, (σ e.1).val⟫_ℝ)
  ring

theorem continuous_current (β : ℝ) (E : Axes N) (e : LatticeBond) :
    Continuous (current β (whirl E) e.2 e.1 : SpinConfiguration N → ℝ) :=
  continuous_const.mul (((whirl E).continuous.comp (continuous_subtypeVal.comp
    (continuous_apply e.1))).inner (continuous_subtypeVal.comp (continuous_apply _)))

theorem continuous_surge (β : ℝ) (E : Axes N) (P : Finset LatticeBond) (b : LatticeBond → ℝ) :
    Continuous (surge β E P b) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_current β E e)

/-- The conditional mean of a product of the two coordinates. -/
theorem quench_product (β : ℝ) (E : Axes N) (x y : Site) (σ : SpinConfiguration N) :
    quench β 0 E (fun τ => coordinate E.p τ x * coordinate E.q τ y) σ =
      height β 0 (amplitude E.p σ) x * height β 0 (amplitude E.q σ) y := by
  have h := quench_mul_coordinates β 0 E (fun ξ => ξ x) (fun ξ => ξ y) σ
  refine h.trans (congrArg₂ (· * ·) ?_ ?_) <;>
  · simp only [tinted, integral_mul_const]
    exact mul_comm _ _

/-- The conditional mean of a weighted sum of currents. -/
theorem quench_surge (β : ℝ) (E : Axes N) (P : Finset LatticeBond) (b : LatticeBond → ℝ)
    (σ : SpinConfiguration N) :
    ∫ ω, lift E (surge β E P b) σ ω ∂signLaw β E σ = ∑ e ∈ P, b e * drift β E e σ := by
  have hc (x y : Site) : Continuous fun τ : SpinConfiguration N =>
      coordinate E.p τ x * coordinate E.q τ y :=
    (continuous_coordinate_at E.p x).mul (continuous_coordinate_at E.q y)
  have hi (x y : Site) := integrable_signs (β := β) (E := E)
    (continuous_lift_right (E := E) (hc x y) σ) σ
  have h1 (e : LatticeBond) : ∫ ω, lift E (current β (whirl E) e.2 e.1) σ ω ∂signLaw β E σ =
      drift β E e σ := by
    have h2 (ω) : lift E (current β (whirl E) e.2 e.1) σ ω =
        β * lift E (fun τ => coordinate E.p τ e.1 * coordinate E.q τ (target e)) σ ω -
          β * lift E (fun τ => coordinate E.p τ (target e) * coordinate E.q τ e.1) σ ω :=
      current_eq β E e _
    simp only [h2]
    rw [integral_sub ((hi _ _).const_mul β) ((hi _ _).const_mul β), integral_const_mul,
      integral_const_mul, ← quench_eq (hc _ _), ← quench_eq (hc _ _), quench_product, quench_product,
      drift]
    ring
  have h3 (ω) : lift E (surge β E P b) σ ω =
      ∑ e ∈ P, b e * lift E (current β (whirl E) e.2 e.1) σ ω := rfl
  simp only [h3]
  rw [integral_finsetSum _ fun e _ => (integrable_signs (continuous_lift_right
    (continuous_current β E e) σ) σ).const_mul _]
  simp only [integral_const_mul, h1]

theorem measurable_drift (hβ : 0 ≤ β) (E : Axes N) (e : LatticeBond) :
    Measurable (drift β E e) := by
  have hp := Compact.measurable_height_axis (N := N) hβ E.norm_p
  have hq := Compact.measurable_height_axis (N := N) hβ E.norm_q
  exact (((hp _).mul (hq _)).sub ((hq _).mul (hp _))).const_mul β

/-- The moments of the weighted sums of the currents. -/
theorem exists_surge_moment (hβ : 0 < β) (hν : IsPhase β ν) (E : Axes N) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset LatticeBond) (b : LatticeBond → ℝ),
      ∫ σ, surge β E P b σ ^ (2 * n) ∂ν.toMeasure ≤ C * (∑ e ∈ P, b e ^ 2) ^ n := by
  obtain ⟨C, δ, hC, hδ, h⟩ := Joint.exists_current_exponential_bound hβ hν
    (T := whirl E) (planeRotation_skew _ _)
  let K := 2 * (2 * n).factorial * Real.exp (C * δ ^ 2) / δ ^ (2 * n)
  refine ⟨max 1 K, zero_le_one.trans (le_max_left _ _), fun P b => ?_⟩
  let s := ∑ e ∈ P, b e ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun e _ => sq_nonneg _
  rcases hs.eq_or_lt with h0 | h0
  · have hb : ∀ e ∈ P, b e = 0 := fun e he => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => sq_nonneg (b e)).mp h0.symm e he
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have h1 (σ : SpinConfiguration N) : surge β E P b σ = 0 :=
      Finset.sum_eq_zero fun e he => by rw [hb e he, zero_mul]
    change _ ≤ _ * s ^ n
    rw [← h0]
    simp only [h1]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [zero_pow (by omega), zero_pow (by omega)]
      simp
  · have hq : 0 < √s := Real.sqrt_pos.mpr h0
    let t := δ / √s
    have ht : 0 < t := div_pos hδ hq
    have hts : t ^ 2 * s = δ ^ 2 := by
      rw [div_pow, Real.sq_sqrt hs]
      field_simp
    have hle (r : ℝ) (hr : |r| = t) : ∫ σ, Real.exp (r * surge β E P b σ) ∂ν.toMeasure ≤
        Real.exp (C * δ ^ 2) := by
      have hr2 : r ^ 2 = t ^ 2 := by rw [← sq_abs, hr]
      have h1 := h P (fun e => r * b e) fun e he => by
        rw [abs_mul, hr]
        have h2 : |b e| ≤ √s := Real.abs_le_sqrt
          (Finset.single_le_sum (f := fun e => b e ^ 2) (fun e _ => sq_nonneg _) he)
        calc t * |b e| ≤ t * √s := mul_le_mul_of_nonneg_left h2 ht.le
          _ = δ := div_mul_cancel₀ _ hq.ne'
      simp only [mul_pow, ← Finset.mul_sum, hr2, mul_assoc] at h1
      change _ ≤ Real.exp (C * (t ^ 2 * s)) at h1
      rwa [hts] at h1
    have h1 := Joint.even_moment_le (continuous_surge β E P b) (hle t (abs_of_pos ht))
      (hle (-t) (by rw [abs_neg, abs_of_pos ht])) n
    have h2 : t ^ (2 * n) * s ^ n = δ ^ (2 * n) := by rw [pow_mul, ← mul_pow, hts, ← pow_mul]
    have h3 : ∫ σ, surge β E P b σ ^ (2 * n) ∂ν.toMeasure ≤ K * s ^ n := by
      refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) (pow_pos ht (2 * n))
      rw [mul_left_comm, h2]
      simp only [K]
      field_simp
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hs n))

/-- The moments of the weighted sums of the conditional means. -/
theorem exists_drift_moment (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset LatticeBond) (b : LatticeBond → ℝ),
      ∫ σ, (∑ e ∈ P, b e * drift β E e σ) ^ (2 * n) ∂ν.toMeasure ≤ C * (∑ e ∈ P, b e ^ 2) ^ n := by
  obtain ⟨C, hC, h⟩ := exists_surge_moment hβ hν E n
  refine ⟨C, hC, fun P b => le_trans ?_ (h P b)⟩
  have hF := continuous_surge β E P b
  have hF2 : Continuous fun σ => surge β E P b σ ^ (2 * n) := hF.pow _
  rw [Cut.disintegrates hβ hν ha _ hF2]
  have h1 (σ : SpinConfiguration N) : (∑ e ∈ P, b e * drift β E e σ) ^ (2 * n) ≤
      quench β 0 E (fun σ => surge β E P b σ ^ (2 * n)) σ := by
    rw [← quench_surge, quench_eq hF2]
    exact ((even_two_mul n).convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow _).continuousOn
      isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
      (integrable_signs (continuous_lift_right hF σ) σ)
      (integrable_signs (continuous_lift_right hF2 σ) σ)
  exact integral_mono_of_nonneg (.of_forall fun σ => (even_two_mul n).pow_nonneg _)
    (integrable_quench hβ.le 0 E hF2) (.of_forall h1)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
