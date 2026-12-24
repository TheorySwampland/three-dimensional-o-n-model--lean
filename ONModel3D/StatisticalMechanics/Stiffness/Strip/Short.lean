module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Family
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Small
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The part of the velocity from the conditional covariance of the signs is of order
R ^ (-2) and has a stretched exponential decay away from the source, in every moment
of positive order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n L : ℕ}

/-- The row sum of the covariances has all moments, with decay in the distance. -/
theorem exists_row_moment (hβ : 0 ≤ β) {v : SpinSpace N} (hd : Span.HasDecay β E ν v) (q : ℕ) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ (Q : Finset Site) (x : Site) (l : ℕ), (∀ y ∈ Q, (l:ℝ) ≤ dist x y) →
      ∫ η, (∑ y ∈ Q, covariance β 0 (amplitude v η) x y) ^ (q + 1) ∂(shade E ν).toMeasure ≤
        C * Real.exp (-(b * (l:ℝ) ^ (1/4 : ℝ))) := by
  obtain ⟨C₀, c, hc, h0⟩ := hd
  obtain ⟨C, b, hC, hb, h⟩ := exists_family_moment (Ω := SpinConfiguration N)
    (le_max_right C₀ 0) hc q
  refine ⟨C, b, hC, hb, fun Q x l hl => h (shade E ν).toMeasure _ Q x l
    (fun y => Span.measurable_covariance hβ v x y) (fun y η => ⟨Span.covariance_nonneg hβ v η x y,
      Color.covariance_le_one hβ le_rfl (amplitude_nonneg' v η) x y⟩) (fun y => ?_) hl⟩
  rw [Frozen.stretched_dist]
  exact (h0 x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

theorem abs_short_le (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) {g : Site → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (x : Site) (η : SpinConfiguration N) : |short β E L R g x η| ≤
      (∑ y ∈ box (L * R), covariance β 0 (amplitude E.p η) x y) / (R:ℝ) ^ 2 := by
  have hm : |magnet β 0 (amplitude E.q η) x| ≤ 1 := abs_magnet_le_one β 0 _ x
  rw [short, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (R:ℝ))]
  refine (mul_le_of_le_one_left (by positivity) hm).trans (div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)) (sq_nonneg _))
  have h0 := Span.covariance_nonneg hβ E.p η x y
  have ha := Span.amplitude_mem_p E η y
  rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg h0]
  exact (mul_le_of_le_one_right (mul_nonneg ha.1 h0) (hg y)).trans (mul_le_of_le_one_left h0 ha.2)

theorem measurable_short (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) (g : Site → ℝ) (x : Site) :
    Measurable (short β E L R g x) := by
  refine Measurable.mul ?_ ((Finset.measurable_fun_sum _ fun y _ =>
    ((Local.measurable_amplitude E.p y).mul (Span.measurable_covariance hβ E.p x y)).mul_const _).div_const _)
  exact measurable_magnet hβ 0 ⟨E.q, mem_sphere_zero_iff_norm.mpr E.norm_q⟩ x

theorem measurable_balancedShort (hβ : 0 ≤ β) (E : Axes N) (hn : 1 ≤ n) (c d₀ : ℝ) (L R : ℕ)
    (g : Site → ℝ) (x : Site) : Measurable (balancedShort β E n c d₀ L R g x) :=
  ((measurable_lead hβ E hn c d₀ L R).mul (measurable_short hβ E L R g x)).sub
    ((measurable_offset hβ E hn c d₀ L R g).mul (measurable_short hβ E L R 1 x))

theorem abs_balancedShort_le (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ)
    {g : Site → ℝ} (hg : ∀ x, |g x| ≤ 1) (x : Site) (η : SpinConfiguration N) :
    |balancedShort β E n c d₀ L R g x η| ≤
      2 * ((∑ y ∈ box (L * R), covariance β 0 (amplitude E.p η) x y) / (R:ℝ) ^ 2) := by
  have h1 := lead_mem β E n c d₀ L R η
  have h2 := abs_short_le hβ E L R hg x η
  have h3 := abs_short_le hβ E L R (g := 1) (fun _ => by simp) x η
  rw [two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg h1.1]; exact h1.2)).trans h2
  · exact (mul_le_of_le_one_left (abs_nonneg _) (abs_offset_le hβ E n c d₀ L R hg η)).trans h3

theorem shortDecay (hβ : 0 ≤ β) (hn : 1 ≤ n) (hd : Span.HasDecay β E ν E.p) :
    ShortDecay β E ν n c d₀ L := by
  intro q hq
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  obtain ⟨C, b, hC, hb, h⟩ := exists_row_moment hβ hd k
  refine ⟨2 ^ (k + 1) * C, b, hb, fun R hR g hg x l hl => ?_⟩
  have hR0 : (R:ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  let F (η : SpinConfiguration N) := ∑ y ∈ box (L * R), covariance β 0 (amplitude E.p η) x y
  have hF0 (η) : 0 ≤ F η := Finset.sum_nonneg fun y _ => Span.covariance_nonneg hβ E.p η x y
  have hF1 (η) : F η ≤ (box (L * R)).card := by
    refine (Finset.sum_le_sum fun y _ => Color.covariance_le_one hβ le_rfl
      (amplitude_nonneg' E.p η) x y).trans_eq (by simp)
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun y _ => Span.measurable_covariance hβ E.p x y
  have hp (η : SpinConfiguration N) :
      |(R:ℝ) ^ 2 * balancedShort β E n c d₀ L R g x η| ^ (k + 1) ≤ 2 ^ (k + 1) * F η ^ (k + 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg (R:ℝ))]
    refine (mul_le_mul_of_nonneg_left (abs_balancedShort_le hβ E n c d₀ L R hg x η)
      (sq_nonneg _)).trans_eq ?_
    change (R:ℝ) ^ 2 * (2 * (F η / (R:ℝ) ^ 2)) = _
    field_simp
  have hi : Integrable (fun η => 2 ^ (k + 1) * F η ^ (k + 1)) (shade E ν).toMeasure := by
    refine (Integrable.of_bound (hFm.pow_const _).aestronglyMeasurable
      (((box (L * R)).card : ℝ) ^ (k + 1)) (.of_forall fun η => ?_)).const_mul _
    rw [Real.norm_of_nonneg (pow_nonneg (hF0 η) _)]
    exact pow_le_pow_left₀ (hF0 η) (hF1 η) _
  have hm := ((measurable_balancedShort hβ E hn c d₀ L R g x).const_mul ((R:ℝ) ^ 2)).abs.pow_const (k + 1)
  have hi' := hi.mono' hm.aestronglyMeasurable (.of_forall fun η => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hp η)
  refine ⟨hi', (integral_mono hi' hi hp).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ x l hl) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
