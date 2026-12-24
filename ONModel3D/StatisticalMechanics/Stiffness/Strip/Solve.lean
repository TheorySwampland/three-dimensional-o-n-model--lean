module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Reading
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Quadrant
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Tail
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Source
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Value
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Dual
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Decay
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Phase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The balanced potential solves the equation of the paths away from the sites which
the coefficients read, with a source which is small far from the origin,
continuity/strip-tail.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Directional (adjacent)
open Local (profile)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L R : ℕ}
  {g : Site → ℝ}

/-- The equation of the potential at a single site. -/
theorem solves (hβ : 0 ≤ β) (E : Axes N) : Solves β E := by
  intro R Q g S hR x _ η hη
  obtain ⟨hp, hq, hM, hN⟩ := hη x
  have hR0 : (R:ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  have h := hasDerivAt_potential_angle (E := E) hβ (le_refl (0:ℝ)) hp hq hM hN hR0 Q g
  refine h.congr_deriv ?_
  rw [zero_mul, zero_mul, zero_add]
  refine congrArg₂ (· - ·) (congrArg (· / _) (Finset.sum_congr rfl fun y hy => ?_)) rfl
  rw [Walk.rate, ite_eq_left hy]
  rfl

/-- The source of the balanced potential. -/
def balancedSource (β : ℝ) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  lead β E n c d₀ L R η * source β E R (box (L * R)) g x η -
    offset β E n c d₀ L R g η * source β E R (box (L * R)) 1 x η

theorem balanced_relaxes (hβ : 0 ≤ β) (hn : 1 ≤ n) (hL : 1 ≤ L) (hR : max 1 (Span.reach n) ≤ R)
    (g : Site → ℝ) {S : Finset Site} (hS : ∀ x ∈ S, x ∉ reading L R) :
    Walk.Relaxes β E S (balanced β E n c d₀ L R g) (balancedSource β E n c d₀ L R g) := by
  intro x hx η hη
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have h1 := solves hβ E R (box (L * R)) g S hR1 x hx η hη
  have h2 := solves hβ E R (box (L * R)) 1 S hR1 x hx η hη
  obtain ⟨h3, h4⟩ := lead_congr (β := β) (E := E) (c := c) (d₀ := d₀) hn hL ((le_max_right _ _).trans hR) g
  have hsw (θ : ℝ) : ∀ z ∈ (reading L R : Set Site), swirlAt E x θ η z = η z := fun z hz =>
    Function.update_of_ne (fun h : z = x => hS x hx (h ▸ Finset.mem_coe.mp hz)) _ _
  have e : (fun θ => balanced β E n c d₀ L R g x (swirlAt E x θ η)) = fun θ =>
      lead β E n c d₀ L R η * bulk β E R (box (L * R)) g x (swirlAt E x θ η) -
        offset β E n c d₀ L R g η * bulk β E R (box (L * R)) 1 x (swirlAt E x θ η) := by
    funext θ
    rw [balanced, h3 (hsw θ), h4 (hsw θ)]
  rw [e]
  refine ((h1.const_mul _).sub (h2.const_mul _)).congr_deriv ?_
  have e1 : ∑ y ∈ adjacent x, Walk.rate β E x y η * (balanced β E n c d₀ L R g x η -
      balanced β E n c d₀ L R g y η) = lead β E n c d₀ L R η * ∑ y ∈ adjacent x, Walk.rate β E x y η *
        (bulk β E R (box (L * R)) g x η - bulk β E R (box (L * R)) g y η) -
          offset β E n c d₀ L R g η * ∑ y ∈ adjacent x, Walk.rate β E x y η *
            (bulk β E R (box (L * R)) 1 x η - bulk β E R (box (L * R)) 1 y η) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [balanced]
    ring
  rw [e1, balancedSource]
  ring

theorem measurable_source (hβ : 0 ≤ β) (E : Axes N) (R : ℕ) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) : Measurable (source β E R Q g x) :=
  ((Local.measurable_amplitude E.q x).mul (measurable_pull hβ 0 (Local.axisP E) Q g x)).div_const _

theorem measurable_balancedSource (hβ : 0 ≤ β) (E : Axes N) (hn : 1 ≤ n) (c d₀ : ℝ) (L R : ℕ)
    (g : Site → ℝ) (x : Site) : Measurable (balancedSource β E n c d₀ L R g x) :=
  ((measurable_lead hβ E hn c d₀ L R).mul (measurable_source hβ E R _ g x)).sub
    ((measurable_offset hβ E hn c d₀ L R g).mul (measurable_source hβ E R _ 1 x))

theorem abs_source_le (hβ : 0 ≤ β) (E : Axes N) (hR : 1 ≤ R) (Q : Finset Site) (hg : ∀ x, |g x| ≤ 1)
    (x : Site) (η : SpinConfiguration N) : |source β E R Q g x η| ≤ (if x ∈ Q then (1:ℝ) else 0) +
      6 * β * ∑ j ∈ Q ×ˢ Local.star x, covariance β 0 (amplitude E.p η) j.2 j.1 := by
  have h1 := Color.abs_pull_le hβ le_rfl (Span.amplitude_mem_p E η) (fun y _ => hg y) (Q := Q) x
  rw [zero_add] at h1
  refine le_trans ?_ h1
  have h2 := Span.amplitude_mem_q E η x
  have hR1 : (1:ℝ) ≤ (R:ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hR)
  rw [source, abs_div, abs_mul, abs_of_nonneg h2.1, abs_of_nonneg (sq_nonneg (R:ℝ))]
  exact (div_le_self (mul_nonneg h2.1 (abs_nonneg _)) hR1).trans (mul_le_of_le_one_left (abs_nonneg _) h2.2)

theorem abs_balancedSource_le (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (hR : 1 ≤ R)
    (hg : ∀ x, |g x| ≤ 1) (x : Site) (η : SpinConfiguration N) :
    |balancedSource β E n c d₀ L R g x η| ≤ 2 * ((if x ∈ box (L * R) then (1:ℝ) else 0) +
      6 * β * ∑ j ∈ box (L * R) ×ˢ Local.star x, covariance β 0 (amplitude E.p η) j.2 j.1) := by
  have h1 := lead_mem β E n c d₀ L R η
  have h2 := abs_source_le hβ E hR (box (L * R)) hg x η
  have h3 := abs_source_le hβ E hR (box (L * R)) (g := 1) (fun _ => by simp) x η
  rw [two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg h1.1]; exact h1.2)).trans h2
  · exact (mul_le_of_le_one_left (abs_nonneg _) (abs_offset_le hβ E n c d₀ L R hg η)).trans h3

/-- The source is bounded at each scale. -/
theorem exists_source_bound (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (hR : 1 ≤ R)
    (hg : ∀ x, |g x| ≤ 1) : ∃ B : ℝ, ∀ x η, |balancedSource β E n c d₀ L R g x η| ≤ B := by
  refine ⟨2 * (1 + 6 * β * ((box (L * R)).card * 7)), fun x η =>
    (abs_balancedSource_le hβ E n c d₀ hR hg x η).trans ?_⟩
  have h1 : (if x ∈ box (L * R) then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h2 : ∑ j ∈ box (L * R) ×ˢ Local.star x, covariance β 0 (amplitude E.p η) j.2 j.1 ≤
      (box (L * R)).card * 7 := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => Color.covariance_le_one hβ le_rfl
      (amplitude_nonneg' E.p η) _ _).trans ?_
    rw [nsmul_eq_mul, mul_one, Finset.card_product]
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Local.card_star x) (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6 * β)
  linarith

/-- The second moment of the source far from the origin. -/
theorem exists_source_moment (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (n : ℕ)
    (c d₀ : ℝ) (L : ℕ) : ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ R : ℕ, 1 ≤ R → ∀ g : Site → ℝ,
      (∀ x, |g x| ≤ 1) → ∀ (x : Site) (r : ℝ), 0 < r → (∀ y ∈ box (L * R), r ≤ dist x y) →
        ∫ η, balancedSource β E n c d₀ L R g x η ^ 2 ∂(shade E ν).toMeasure ≤ C * profile b r := by
  obtain ⟨e, he, hs, hu⟩ := Compact.exists_direction hβ hν ha
  obtain ⟨c₀, hc₀, hd⟩ := Local.exists_decays N hβ ha.positive 0
  have hdec : Local.Decays β 0 E ν 18 c₀ := by
    refine hd ν e 0 0 E hs le_rfl le_rfl ha.equal.le (zero_mul _) (zero_mul _)
  obtain ⟨K, b, hK, hb, h⟩ := Color.covariance_sum_moment hdec hβ.le le_rfl 1
  refine ⟨(12 * β) ^ 2 * K, b, by positivity, hb, fun R hR g hg x r hr hx => ?_⟩
  let F (η : SpinConfiguration N) :=
    ∑ j ∈ box (L * R) ×ˢ Local.star x, covariance β 0 (amplitude E.p η) j.2 j.1
  have hF0 (η) : 0 ≤ F η := Finset.sum_nonneg fun j _ => Span.covariance_nonneg hβ.le E.p η _ _
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun j _ => Span.measurable_covariance hβ.le E.p _ _
  have hF1 (η) : F η ≤ (box (L * R) ×ˢ Local.star x).card :=
    (Finset.sum_le_card_nsmul _ _ 1 fun j _ => Color.covariance_le_one hβ.le le_rfl
      (amplitude_nonneg' E.p η) _ _).trans_eq (by simp)
  have hxQ : x ∉ box (L * R) := fun h => by
    have h1 := hx x h
    rw [dist_self] at h1
    linarith
  have hFi : Integrable (fun η => (12 * β) ^ 2 * F η ^ 2) (shade E ν).toMeasure := by
    refine (Integrable.of_bound (hFm.pow_const 2).aestronglyMeasurable
      (((box (L * R) ×ˢ Local.star x).card : ℝ) ^ 2) (.of_forall fun η => ?_)).const_mul _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hF0 η) (hF1 η) 2
  have hle (η) : balancedSource β E n c d₀ L R g x η ^ 2 ≤ (12 * β) ^ 2 * F η ^ 2 := by
    have h1 := abs_balancedSource_le (L := L) hβ.le E n c d₀ hR hg x η
    rw [ite_eq_right hxQ, zero_add] at h1
    rw [← sq_abs, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) (h1.trans_eq ?_) 2
    change 2 * (6 * β * F η) = 12 * β * F η
    ring
  refine (integral_mono_of_nonneg (.of_forall fun η => sq_nonneg _) hFi (.of_forall hle)).trans ?_
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_env (hFm.pow_const 2) fun σ => by simp only [F, amplitude_p_cover]]
  exact h (box (L * R)) x r hr.le hx

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
