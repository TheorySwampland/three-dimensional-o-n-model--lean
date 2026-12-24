module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Exit
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Flow
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Turn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The logarithmic derivative of a mean sign is at most a constant times the
portion of the neighbours of the turned site. The raised heights of one colour
inherit this bound from the derivatives of the amplitude and of the mean sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Color (amplitude covariance height swirlAt)
open Local (single star Reads)
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {Λ : Finset Site} {k z : Site} {v : SpinSpace N}
  {η : SpinConfiguration N}

/-- The mean sign of one colour in a region. -/
def tone (β : ℝ) (Λ : Finset Site) (v : SpinSpace N) (z : Site) (η : SpinConfiguration N) : ℝ :=
  ∫ ω, sign (ω z) ∂(single β 0 (some Λ) (amplitude v η)).toMeasure

theorem raised_eq (β : ℝ) (Λ : Finset Site) (v : SpinSpace N) (z : Site) (η : SpinConfiguration N) :
    raised β Λ (amplitude v η) z = amplitude v η z * tone β Λ v z η := by
  rw [← lifted_some]
  rfl

/-- The environments with positive heights of both colours. -/
def lit (β : ℝ) (E : Axes N) : Set (SpinConfiguration N) :=
  {η | ∀ z, 0 < height β 0 (amplitude E.p η) z ∧ 0 < height β 0 (amplitude E.q η) z}

/-- The derivative of the mean sign relative to the mean sign, by the portion of
the neighbours of the turned site. -/
theorem pull_le_portion (hβ : 0 < β) (ha : ∀ z, amplitude v η z ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 < height β 0 (amplitude v η) z) :
    amplitude v η k * pull β (some Λ) (amplitude v η) k z ≤
      rigidity β * portion β v (star k) z η * tone β Λ v z η := by
  have h0 := fun z => (ha z).1
  have hm : height β 0 (amplitude v η) z ≤ tone β Λ v z η := by
    have h1 := height_le_raised hβ.le h0 Λ z
    rw [raised_eq] at h1
    have h2 : 0 ≤ tone β Λ v z η := (pos_of_mul_pos_right (hz.trans_le h1) (h0 z)).le
    exact h1.trans (mul_le_of_le_one_left h2 (ha z).2)
  have hr : 0 ≤ rigidity β := (mul_nonneg (by norm_num) hβ.le).trans (le_rigidity hβ)
  have hS : 0 ≤ ∑ w ∈ star k, covariance β 0 (amplitude v η) z w :=
    Finset.sum_nonneg fun w _ => Color.covariance_nonneg hβ.le le_rfl h0 z w
  rw [portion]
  rcases min_choice (1:ℝ) ((∑ w ∈ star k, covariance β 0 (amplitude v η) z w) /
    height β 0 (amplitude v η) z) with h | h
  · rw [h, mul_one]
    exact pull_le hβ ha Λ k z
  · rw [h]
    have h1 := abs_pull_le hβ.le ha (some Λ) k z
    have h2 := mul_le_mul_of_nonneg_right (le_rigidity hβ) hS
    have h3 : ∑ w ∈ star k, covariance β 0 (amplitude v η) z w ≤
        (∑ w ∈ star k, covariance β 0 (amplitude v η) z w) / height β 0 (amplitude v η) z *
          tone β Λ v z η := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hz]
      exact mul_le_mul_of_nonneg_left hm hS
    calc _ ≤ amplitude v η k * |pull β (some Λ) (amplitude v η) k z| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (h0 k)
      _ ≤ |pull β (some Λ) (amplitude v η) k z| := mul_le_of_le_one_left (abs_nonneg _) (ha k).2
      _ ≤ _ := (h1.trans h2).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 hr)

/-- The common form of both colours. The amplitude at the turned site has the
derivative j and the mean sign has the derivative t. -/
theorem flows_raised (hβ : 0 < β) (ha : ∀ η z, amplitude v η z ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ neighborhood Λ) {w j t : SpinConfiguration N → ℝ}
    (hv : ∀ η ∈ inner E (neighborhood Λ : Set Site), ∀ z ∈ neighborhood Λ, 0 < amplitude v η z)
    (hl : ∀ η ∈ lit β E, ∀ z, 0 < height β 0 (amplitude v η) z)
    (hj : Continuous j) (ht : Continuous t)
    (hm : Continuous (tone β Λ v z))
    (dj : ∀ η ∈ inner E (neighborhood Λ : Set Site),
      HasDerivAt (fun θ => amplitude v (swirlAt E k θ η) z) (if z = k then j η else 0) 0)
    (dt : ∀ η ∈ inner E (neighborhood Λ : Set Site),
      HasDerivAt (fun θ => tone β Λ v z (swirlAt E k θ η)) (t η) 0)
    (bj : ∀ η, |w η * j η| ≤ amplitude v η k)
    (bt : ∀ η, |w η * t η| ≤ amplitude v η k * pull β (some Λ) (amplitude v η) k z) :
    Flows E k (inner E (neighborhood Λ : Set Site)) (lit β E) w
      (fun η => (if z = k then 1 else 0) + rigidity β * portion β v (star k) z η)
      (fun η => raised β Λ (amplitude v η) z)
      fun η => (if z = k then j η else 0) * tone β Λ v z η + amplitude v η z * t η := by
  have ca : Continuous fun η : SpinConfiguration N => amplitude v η z :=
    Cut.Slope.continuous_amplitude v z
  have p1 (η) (hη : η ∈ inner E (neighborhood Λ : Set Site)) : 0 < tone β Λ v z η :=
    mean_pos hβ (fun z => (ha η z).1) (hv η hη) z
  simp only [raised_eq]
  refine ⟨fun η hη => mul_pos (hv η hη z hz) (p1 η hη), (ca.mul hm).continuousOn, ?_,
    fun η hη => ?_, fun η hU hV => ?_⟩
  · refine (Continuous.add (Continuous.mul ?_ hm) (ca.mul ht)).continuousOn
    split_ifs
    exacts [hj, continuous_const]
  · have h := (dj η hη).fun_mul (dt η hη)
    simpa only [Local.swirlAt_zero] using h
  · have h1 := pull_le_portion (Λ := Λ) (k := k) hβ (ha η) (hl η hV z)
    have h2 := (bt η).trans h1
    have h3 := (ha η z).1
    have h4 := (p1 η hU).le
    have e : w η * ((if z = k then j η else 0) * tone β Λ v z η + amplitude v η z * t η) =
        (if z = k then w η * j η else 0) * tone β Λ v z η + amplitude v η z * (w η * t η) := by
      split_ifs <;> ring
    have h5 : |if z = k then w η * j η else 0| ≤ (if z = k then 1 else 0) * amplitude v η z := by
      split_ifs with hk
      · rw [one_mul, hk]
        exact bj η
      · simp
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg h4]
    refine (add_le_add (mul_le_mul_of_nonneg_right h5 h4) (mul_le_mul_of_nonneg_left h2 h3)).trans_eq ?_
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
