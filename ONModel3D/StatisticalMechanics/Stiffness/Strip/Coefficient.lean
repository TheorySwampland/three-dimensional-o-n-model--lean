module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Excess
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Raise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two coefficients are bounded by one, measurable and functions of the
environment, so the balanced potential is a bounded function of the environment.
Where the coefficients do not vanish, the mean height is bounded below and the
mean weight is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Color
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open Stiffness.Compact (bulk)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {n L R : ℕ} {η : SpinConfiguration N} {g : Site → ℝ}

theorem gate_mem (c d₀ a d : ℝ) : gate c d₀ a d ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

/-- Where the coefficients do not vanish, the mean height is large and the mean
weight is small. -/
theorem of_gate_ne_zero (hc : 0 < c) (hd : 0 < d₀) {a d : ℝ} (h : gate c d₀ a d ≠ 0) :
    c ≤ a ∧ d ≤ 2 * d₀ := by
  constructor
  · by_contra hn
    refine h (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _)
    rw [sub_nonpos, div_le_one hc]
    exact (not_le.mp hn).le
  · by_contra hn
    refine h (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_))
    rw [sub_nonpos, le_div_iff₀ hd]
    exact (not_le.mp hn).le

theorem gate_eq_one (hc : 0 < c) (hd : 0 < d₀) {a d : ℝ} (ha : 2 * c ≤ a) (h : d ≤ d₀) :
    gate c d₀ a d = 1 := by
  rw [gate, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · have := (div_le_one hd).mpr h
    linarith
  · have := (le_div_iff₀ hc).mpr ha
    linarith

theorem raised_mem (hβ : 0 ≤ β) (Λ : Finset Site) {v : SpinSpace N} (hv : ‖v‖ = 1)
    (η : SpinConfiguration N) (z : Site) :
    Span.raised β Λ (amplitude v η) z ∈ Set.Icc (0:ℝ) 1 := by
  have h2 := (abs_le.mp (plusBox_abs_le (β := β) (s := 0) (a := amplitude v η) (Λ := Λ)
    (F := fun ω => sign (ω z)) (B := 1) fun ω => (Frozen.sign_abs _).le)).2
  exact ⟨(height_nonneg hβ le_rfl (amplitude_nonneg' v η) z).trans
    (Span.height_le_raised hβ (amplitude_nonneg' v η) Λ z),
    (mul_le_of_le_one_right (abs_nonneg _) h2).trans (Local.amplitude_le_one hv η z)⟩

theorem mass_one_nonneg (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) (η : SpinConfiguration N) :
    0 ≤ mass β E L R 1 η := by
  refine div_nonneg (Finset.sum_nonneg fun x _ => ?_) (by positivity)
  rw [Pi.one_apply, one_mul]
  exact (raised_mem hβ _ E.norm_p η x).1

theorem abs_mass_le (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) (hg : ∀ x, |g x| ≤ 1)
    (η : SpinConfiguration N) : |mass β E L R g η| ≤ mass β E L R 1 η := by
  rw [mass, mass, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (R:ℝ) ^ 3)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => ?_)) (by positivity)
  have h := (raised_mem hβ (zone L R) E.norm_p η x).1
  rw [abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_right (hg x) h

theorem lead_mem (β : ℝ) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ) (η : SpinConfiguration N) :
    lead β E n c d₀ L R η ∈ Set.Icc (0:ℝ) 1 := gate_mem _ _ _ _

theorem abs_offset_le (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ)
    (hg : ∀ x, |g x| ≤ 1) (η : SpinConfiguration N) : |offset β E n c d₀ L R g η| ≤ 1 := by
  have h1 := lead_mem β E n c d₀ L R η
  have h2 := mass_one_nonneg hβ E L R η
  rw [offset, abs_mul, abs_div, abs_of_nonneg h1.1, abs_of_nonneg h2]
  exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) h2) h1.2).trans
    (div_le_one_of_le₀ (abs_mass_le hβ E L R hg η) h2)

theorem abs_balanced_le (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ)
    (hg : ∀ x, |g x| ≤ 1) (x : Site) (η : SpinConfiguration N) :
    |balanced β E n c d₀ L R g x η| ≤ |bulk β E R (box (L * R)) g x η| +
      |bulk β E R (box (L * R)) 1 x η| := by
  have h1 := lead_mem β E n c d₀ L R η
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg h1.1]; exact h1.2)
  · exact mul_le_of_le_one_left (abs_nonneg _) (abs_offset_le hβ E n c d₀ L R hg η)

/-- The balanced potential is bounded at each scale, for every environment. -/
theorem exists_balanced_bound (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ)
    (g : Site → ℝ) : ∃ B : ℝ, ∀ x η, |balanced β E n c d₀ L R g x η| ≤ B := by
  let Q := box (L * R)
  let F := (∑ y ∈ Q, |g y|) / (R:ℝ) ^ 2
  let O := (∑ y ∈ Q, |(1 : Site → ℝ) y|) / (R:ℝ) ^ 2
  let G := ∑ y ∈ Q, |g y|
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hO : 0 ≤ O := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)
  have ho (η : SpinConfiguration N) : |offset β E n c d₀ L R g η| ≤ G := by
    have h1 := lead_mem β E n c d₀ L R η
    have h2 := mass_one_nonneg hβ E L R η
    have h3 : |mass β E L R g η| ≤ G * mass β E L R 1 η := by
      rw [mass, mass, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (R:ℝ) ^ 3), mul_div_assoc']
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have h := (raised_mem hβ (zone L R) E.norm_p η x).1
      rw [abs_mul, abs_of_nonneg h, Pi.one_apply, one_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun y => |g y|) (fun _ _ => abs_nonneg _) hx) h
    rw [offset, abs_mul, abs_div, abs_of_nonneg h1.1, abs_of_nonneg h2]
    exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) h2) h1.2).trans
      (div_le_of_le_mul₀ h2 hG h3)
  refine ⟨F + G * O, fun x η => (abs_sub _ _).trans (add_le_add ?_ ?_)⟩ <;> rw [abs_mul]
  · have h1 := lead_mem β E n c d₀ L R η
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_bulk_le hβ E R _ g x η)
    rw [abs_of_nonneg h1.1]
    exact h1.2
  · exact mul_le_mul (ho η) (abs_bulk_le hβ E R _ 1 x η) (abs_nonneg _) hG

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
