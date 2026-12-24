module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Short
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Small
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Velocity
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Positive
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Potential
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Dose
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Colour
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Statement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The velocity of the potential is its product with the two mean signs plus the
short part. It is at most the product of the two amplitudes times a random
variable with all moments, continuity/balance.md, below (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Span (sway portion portion_mem measurable_portion)

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {L R : ℕ}
  {g : Site → ℝ} {x : Site} {η : SpinConfiguration N}

/-- The velocity of a source, divided by the square of the scale. -/
theorem speed_mul_bulk_add_short (hR : 1 ≤ R) (g : Site → ℝ)
    (h : 0 < height β 0 (amplitude E.p η) x) :
    Walk.speed β E x η * bulk β E R (box (L * R)) g x η + short β E L R g x η =
      velocity β 0 E (box (L * R)) g x η / (R:ℝ) ^ 2 := by
  have hR0 : (R:ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  have h1 := Color.positive_of_height (amplitude_nonneg' E.p η x) h
  have ha := h1.1.ne'
  have hm := h1.2.ne'
  rw [Walk.speed, short, velocity, marked]
  change _ * ((∑ y ∈ _, (_ - _) * g y) / ((R:ℝ) ^ 2 * (amplitude E.p η x * _))) + _ = _
  have e : ∑ y ∈ box (L * R), (kernel β 0 (amplitude E.p η) x y - amplitude E.p η x *
      amplitude E.p η y * covariance β 0 (amplitude E.p η) x y) * g y =
        ∑ y ∈ box (L * R), kernel β 0 (amplitude E.p η) x y * g y - amplitude E.p η x *
          ∑ y ∈ box (L * R), amplitude E.p η y * covariance β 0 (amplitude E.p η) x y * g y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  field_simp
  ring

/-- The random factor of the bound of the velocity. -/
def pace (β : ℝ) (E : Axes N) (L R : ℕ) (g : Site → ℝ) (x : Site) (η : SpinConfiguration N) : ℝ :=
  (6 * β) ^ 2 * |bulk β E R (box (L * R)) g x η| +
    6 * β * (6 * β + 1) * ∑ y ∈ box (L * R), portion β E.p {y} x η

theorem amplitude_mul_covariance_le (hβ : 0 ≤ β) (h : 0 < height β 0 (amplitude E.p η) x)
    (y : Site) : amplitude E.p η y * covariance β 0 (amplitude E.p η) x y ≤
      amplitude E.p η x * ((6 * β + 1) * portion β E.p {y} x η) := by
  let a := amplitude E.p η
  let h0 := height β 0 a x
  let C := covariance β 0 a x y
  have ha (z) : a z ∈ Set.Icc (0:ℝ) 1 := Span.amplitude_mem_p E η z
  have hC : 0 ≤ C := Span.covariance_nonneg hβ E.p η x y
  have hh : h0 ≤ a x := height_le (fun z => (ha z).1) x
  have hr : 0 ≤ C / h0 := div_nonneg hC h.le
  have e : portion β E.p {y} x η = min 1 (C / h0) := by rw [portion, Finset.sum_singleton]
  have h1 : C ≤ a x * (C / h0) := by
    rw [mul_div_assoc', le_div_iff₀ h, mul_comm (a x)]
    exact mul_le_mul_of_nonneg_left hh hC
  have h2 : a y * C ≤ C := mul_le_of_le_one_left hC (ha y).2
  have h3 : a y * C ≤ a x * (6 * β + 1) := by
    by_cases hy : y = x
    · subst hy
      have h4 : C ≤ 1 := Color.covariance_le_one hβ le_rfl (fun z => (ha z).1) y y
      exact mul_le_mul_of_nonneg_left (h4.trans (by linarith)) (ha y).1
    · refine h2.trans ((covariance_le_amplitude hβ ha hy).trans ?_)
      rw [mul_comm (a x)]
      exact mul_le_mul_of_nonneg_right (by linarith) (ha x).1
  change a y * C ≤ a x * ((6 * β + 1) * _)
  rw [e]
  rcases min_choice 1 (C / h0) with h5 | h5 <;> rw [h5]
  · rwa [mul_one]
  · refine h2.trans (h1.trans (mul_le_mul_of_nonneg_left ?_ (ha x).1))
    exact le_mul_of_one_le_left hr (by linarith)

/-- The velocity vanishes with both amplitudes. -/
theorem abs_velocity_le_pace (hβ : 0 ≤ β) (hR : 1 ≤ R) (hg : ∀ x, |g x| ≤ 1)
    (h : 0 < height β 0 (amplitude E.p η) x) :
    |velocity β 0 E (box (L * R)) g x η / (R:ℝ) ^ 2| ≤ sway E x η * pace β E L R g x η := by
  let a := amplitude E.p η
  let b := amplitude E.q η
  have ha (z) : a z ∈ Set.Icc (0:ℝ) 1 := Span.amplitude_mem_p E η z
  have hb (z) : b z ∈ Set.Icc (0:ℝ) 1 := Span.amplitude_mem_q E η z
  have hR1 : (1:ℝ) ≤ (R:ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hR)
  have hM := magnet_le_amplitude hβ le_rfl ha x
  have hN := magnet_le_amplitude hβ le_rfl hb x
  rw [zero_add] at hM hN
  have hM0 := magnet_nonneg hβ le_rfl (fun z => (ha z).1) x
  have hN0 := magnet_nonneg hβ le_rfl (fun z => (hb z).1) x
  have hP0 (y) := (portion_mem hβ E.p {y} x η).1
  rw [← speed_mul_bulk_add_short hR g h]
  refine (abs_add_le _ _).trans ?_
  rw [pace, mul_add]
  refine add_le_add ?_ ?_
  · rw [Walk.speed, abs_mul, abs_of_nonneg (mul_nonneg hM0 hN0), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul hM hN hN0 (by positivity [(ha x).1])).trans_eq ?_)
      (abs_nonneg _)
    change _ = a x * b x * _
    ring
  · have h1 : |∑ y ∈ box (L * R), a y * covariance β 0 a x y * g y| ≤
        a x * ((6 * β + 1) * ∑ y ∈ box (L * R), portion β E.p {y} x η) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      have h2 := mul_nonneg (ha y).1 (Span.covariance_nonneg hβ E.p η x y)
      rw [abs_mul, abs_of_nonneg h2]
      exact (mul_le_of_le_one_right h2 (hg y)).trans (amplitude_mul_covariance_le hβ h y)
    have h3 : 0 ≤ a x * ((6 * β + 1) * ∑ y ∈ box (L * R), portion β E.p {y} x η) :=
      (abs_nonneg _).trans h1
    rw [short, abs_mul, abs_of_nonneg hN0, abs_div, abs_of_nonneg (sq_nonneg (R:ℝ))]
    refine (mul_le_mul hN ((div_le_self (abs_nonneg _) hR1).trans h1) (by positivity)
      (mul_nonneg (by positivity) (hb x).1)).trans_eq ?_
    change _ = a x * b x * _
    ring

theorem measurable_pace (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) (g : Site → ℝ) (x : Site) :
    Measurable (pace β E L R g x) :=
  ((measurable_bulk hβ E R _ g x).abs.const_mul _).add
    ((Finset.measurable_fun_sum _ fun y _ => measurable_portion hβ E.p {y} x).const_mul _)

theorem pace_nonneg (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : 0 ≤ pace β E L R g x η :=
  add_nonneg (by positivity) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => (portion_mem hβ E.p {y} x η).1))

/-- All moments of the random factor are bounded, uniformly in the scale. -/
theorem exists_pace_moment (hβ : 0 ≤ β) (hm : Compact.Moments β E ν)
    (hd : Span.HasDecay β E ν E.p) (ht : Retain.HasPowerTail β E ν E.p) (L q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ x,
      Integrable (fun η => pace β E L R g x η ^ (q + 1)) (shade E ν).toMeasure ∧
        ∫ η, pace β E L R g x η ^ (q + 1) ∂(shade E ν).toMeasure ≤ C := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_bulk_moment hβ hm L (q + 1)
  obtain ⟨C₂, c, hC₂, hc, h2⟩ := Span.exists_portion hβ hd ht
  obtain ⟨C₃, b, hC₃, hb, h3⟩ := exists_family_moment (Ω := SpinConfiguration N) hC₂ hc q
  let A := (6 * β) ^ 2
  let B := 6 * β * (6 * β + 1)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨2 ^ q * (A ^ (q + 1) * C₁ + B ^ (q + 1) * C₃), by positivity, fun R hR g hg x => ?_⟩
  obtain ⟨i1, b1⟩ := h1 R hR _ g (source_box hg R) x
  let P (η : SpinConfiguration N) := ∑ y ∈ box (L * R), portion β E.p {y} x η
  have hP0 (η) : 0 ≤ P η := Finset.sum_nonneg fun y _ => (portion_mem hβ E.p {y} x η).1
  have hPm : Measurable P := Finset.measurable_fun_sum _ fun y _ => measurable_portion hβ E.p {y} x
  have hP1 (η) : P η ≤ (box (L * R)).card :=
    (Finset.sum_le_sum fun y _ => (portion_mem hβ E.p {y} x η).2).trans_eq (by simp)
  have i2 : Integrable (fun η => P η ^ (q + 1)) (shade E ν).toMeasure :=
    Integrable.of_bound (hPm.pow_const _).aestronglyMeasurable (((box (L * R)).card : ℝ) ^ (q + 1))
      (.of_forall fun η => by
        rw [Real.norm_of_nonneg (pow_nonneg (hP0 η) _)]
        exact pow_le_pow_left₀ (hP0 η) (hP1 η) _)
  have b2 : ∫ η, P η ^ (q + 1) ∂(shade E ν).toMeasure ≤ C₃ := by
    refine (h3 (shade E ν).toMeasure (fun y => portion β E.p {y} x) (box (L * R)) x 0
      (fun y => measurable_portion hβ E.p {y} x) (fun y η => portion_mem hβ E.p {y} x η) (fun y => ?_)
        fun y _ => by rw [Nat.cast_zero]; exact dist_nonneg).trans
          (mul_le_of_le_one_right hC₃ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    rw [Frozen.stretched_dist]
    refine (Walk.integral_le_of_lintegral (measurable_portion hβ E.p {y} x).aestronglyMeasurable
      (fun η => (portion_mem hβ E.p {y} x η).1) (by positivity) ?_).2
    exact h2 x (dist x y) {y} dist_nonneg fun w hw => by rw [Finset.mem_singleton.mp hw]
  have hi : Integrable (fun η => 2 ^ q * (A ^ (q + 1) * |bulk β E R (box (L * R)) g x η| ^ (q + 1) +
      B ^ (q + 1) * P η ^ (q + 1))) (shade E ν).toMeasure :=
    ((i1.const_mul _).add (i2.const_mul _)).const_mul _
  have hp (η : SpinConfiguration N) : pace β E L R g x η ^ (q + 1) ≤
      2 ^ q * (A ^ (q + 1) * |bulk β E R (box (L * R)) g x η| ^ (q + 1) +
        B ^ (q + 1) * P η ^ (q + 1)) := by
    rw [← mul_pow, ← mul_pow]
    exact add_pow_le (mul_nonneg hA (abs_nonneg _)) (mul_nonneg hB (hP0 η)) (q + 1)
  have hi' := hi.mono' ((measurable_pace hβ E L R g x).pow_const (q + 1)).aestronglyMeasurable
    (.of_forall fun η => by
      rw [Real.norm_of_nonneg (pow_nonneg (pace_nonneg hβ E L R g x η) _)]
      exact hp η)
  refine ⟨hi', (integral_mono hi' hi hp).trans ?_⟩
  rw [integral_const_mul, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul]
  gcongr

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
