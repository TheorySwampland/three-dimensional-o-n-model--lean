module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Decay
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope.Smooth
import Mathlib.Tactic.Linarith

/-! Conditional expectations of local spin functions given the environment. Their
quadrant derivatives are explicit, and away from the sites which the function
reads all moments of the derivative decay like a stretched exponential,
continuity/scalar-variance/field.md (7). Positive signs outside a ball of
radius `R` around these sites give an approximation by a function of the
environment in this ball with an error of the same kind, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open Filter MeasureTheory
open Mark (Axes)
open Color (amplitude cover covered paint quench swirl swirlAt)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace Topology

variable {N : ℕ+} {β s C c : ℝ} {E : Axes N} {v : Option (Finset Site)}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {η : SpinConfiguration N}
  {A Λ : Finset Site} {x : Site} {F : SpinConfiguration N → ℝ}
  {D : Site → SpinConfiguration N → ℝ} {B : ℝ}

/-- The conditional expectation given the environment, in a region with
positive exterior signs or in infinite volume. -/
def quenchIn (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (F : SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  ∫ p, F (paint E p.1 p.2 (cover E σ)) ∂pairLaw β s E v σ

theorem quench_eq (hF : DependsOn F (A : Set Site)) :
    quench β s E F = quenchIn β s E none F := by
  funext σ
  have h := integral_pair (β := β) (s := s) (E := E) (v := none) (η := σ)
    (Cut.Slope.reads_paint (E := E) hF (cover E σ))
  exact h.symm

theorem pairLaw_cover (β s : ℝ) (E : Axes N) (v : Option (Finset Site))
    (σ : SpinConfiguration N) : pairLaw β s E v (cover E σ) = pairLaw β s E v σ := by
  rw [pairLaw, Color.amplitude_p_cover, Color.amplitude_q_cover, pairLaw]

/-- The derivative of a conditional expectation in the quadrant angle at `x`. -/
def quenchSlope (β s : ℝ) (E : Axes N) (F : SpinConfiguration N → ℝ)
    (D : Site → SpinConfiguration N → ℝ) (x : Site) (η : SpinConfiguration N) : ℝ :=
  ∫ p, sign (p.1 x) * sign (p.2 x) * D x (paint E p.1 p.2 (cover E η)) ∂pairLaw β s E none η +
    pairCov β s E η (fun p => F (paint E p.1 p.2 (cover E η))) (score β s E none x η)

/-- Small turns stay in the first quadrant. -/
theorem eventually_covered (hη : η ∈ covered E) (hp : 0 < ⟪E.p, (η x).val⟫_ℝ)
    (hq : 0 < ⟪E.q, (η x).val⟫_ℝ) : ∀ᶠ θ in 𝓝 (0 : ℝ), swirlAt E x θ η ∈ covered E := by
  have h1 : Continuous fun θ : ℝ => ⟪E.p, (swirl E θ (η x)).val⟫_ℝ := by
    simp only [p_swirl]
    fun_prop
  have h2 : Continuous fun θ : ℝ => ⟪E.q, (swirl E θ (η x)).val⟫_ℝ := by
    simp only [q_swirl]
    fun_prop
  have h1' : 0 < ⟪E.p, (swirl E 0 (η x)).val⟫_ℝ := by simpa [p_swirl] using hp
  have h2' : 0 < ⟪E.q, (swirl E 0 (η x)).val⟫_ℝ := by simpa [q_swirl] using hq
  filter_upwards [h1.continuousAt.eventually_const_lt h1',
    h2.continuousAt.eventually_const_lt h2'] with θ h3 h4 y
  by_cases hy : y = x
  · subst hy
    simp only [swirlAt, Function.update_self]
    exact ⟨h3.le, h4.le⟩
  · simp only [swirlAt, Function.update_of_ne hy]
    exact hη y

theorem hasDerivAt_quench (hβ : 0 ≤ β) (hF : DependsOn F (A : Set Site))
    (hd : ∀ x σ, HasDerivAt (fun θ => F (swirlAt E x θ σ)) (D x σ) 0) (hη : η ∈ covered E)
    (hp : 0 < ⟪E.p, (η x).val⟫_ℝ) (hq : 0 < ⟪E.q, (η x).val⟫_ℝ) :
    HasDerivAt (fun θ => quench β s E F (swirlAt E x θ η)) (quenchSlope β s E F D x η) 0 := by
  have h := hasDerivAt_pair (s := s) hβ none hp hq
    (F := fun θ p => F (paint E p.1 p.2 (swirlAt E x θ η)))
    (fun θ => Cut.Slope.reads_paint hF _) (Cut.Slope.hasDerivAt_paint hd x η)
  simp only [swirlAt_zero] at h
  have h1 : quenchSlope β s E F D x η =
      ∫ p, sign (p.1 x) * sign (p.2 x) * D x (paint E p.1 p.2 η) ∂pairLaw β s E none η +
        (∫ p, F (paint E p.1 p.2 η) * score β s E none x η p ∂pairLaw β s E none η -
          (∫ p, F (paint E p.1 p.2 η) ∂pairLaw β s E none η) *
            ∫ p, score β s E none x η p ∂pairLaw β s E none η) := by
    rw [quenchSlope, Color.cover_of_mem hη]
    rfl
  rw [h1]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_covered hη hp hq] with θ hθ
  rw [quench_eq hF, quenchIn, Color.cover_of_mem hθ]

/-- All moments of the covariance of two distant local functions. -/
theorem Decays.cov_moment (h : Decays β s E ν C c) (hβ : 0 ≤ β) {S : Finset Site}
    {f g : SpinConfiguration N → Tables → ℝ} {B B' r : ℝ} (hf : ∀ σ, Reads A (f σ))
    (hfm : ∀ p, Measurable fun σ => f σ p) (hB : ∀ σ p, |f σ p| ≤ B)
    (hg : ∀ σ, Reads S (g σ)) (hgm : ∀ p, Measurable fun σ => g σ p)
    (hB' : ∀ σ p, |g σ p| ≤ B') (hr : 0 ≤ r) (hd : ∀ x ∈ A, ∀ y ∈ S, r ≤ dist x y)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫ σ, |pairCov β s E σ (f σ) (g σ)| ^ p ∂ν.toMeasure ≤
      (B * B' * (4 * A.card * S.card)) ^ (p - 1) *
        (B * B' * (A.card * S.card * (C * profile c r))) := by
  obtain ⟨σ₀⟩ : Nonempty (SpinConfiguration N) := ν.toMeasure.nonempty_of_neZero
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hB σ₀ (fun _ => true, fun _ => true))
  have h0' : 0 ≤ B' := (abs_nonneg _).trans (hB' σ₀ (fun _ => true, fun _ => true))
  have hm : Measurable fun σ => pairCov β s E σ (f σ) (g σ) :=
    (measurable_pair hβ s E none (A := A ∪ S) (fun σ =>
      ((hf σ).mono Finset.subset_union_left).map₂ ((hg σ).mono Finset.subset_union_right)
        (· * ·)) fun p => (hfm p).mul (hgm p)).sub
      ((measurable_pair hβ s E none hf hfm).mul (measurable_pair hβ s E none hg hgm))
  have hK (σ : SpinConfiguration N) : |pairCov β s E σ (f σ) (g σ)| ≤
      B * B' * (4 * A.card * S.card) := by
    refine (abs_pair_cov_le hβ (hf σ) (hB σ) (hg σ) (hB' σ)).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg h0 h0'))
    have h1 (x : Site) : ∑ y ∈ S, pairCovariance β s E σ x y ≤ S.card * 4 :=
      (Finset.sum_le_card_nsmul _ _ 4 fun y _ =>
        pairCovariance_le_four hβ E σ x y).trans_eq (nsmul_eq_mul _ _)
    have h2 : ∑ x ∈ A, ∑ y ∈ S, pairCovariance β s E σ x y ≤ A.card * (S.card * 4) :=
      (Finset.sum_le_card_nsmul _ _ (S.card * 4 : ℝ) fun x _ => h1 x).trans_eq (nsmul_eq_mul _ _)
    exact h2.trans_eq (by ring)
  exact (integral_rpow_le hm hK hp).trans (mul_le_mul_of_nonneg_left
    (h.cov_le hβ hf hB hg hB' hr hd) (Real.rpow_nonneg ((abs_nonneg _).trans (hK σ₀)) _))

/-- Away from the sites which the function reads, every moment of the quadrant
derivative of the conditional expectation is small. -/
theorem Decays.slope_moment (h : Decays β s E ν C c) (hβ : 0 ≤ β) (hs : 0 ≤ s) {p : ℝ}
    (hp : 1 ≤ p) (A : Finset Site) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : SpinConfiguration N → ℝ)
      (D : Site → SpinConfiguration N → ℝ) (B : ℝ), Measurable F → DependsOn F (A : Set Site) →
      (∀ σ, |F σ| ≤ B) → ∀ (x : Site) (r : ℝ), (∀ σ, D x σ = 0) → 0 ≤ r →
        (∀ a ∈ A, r ≤ dist a x) →
          ∫ σ, |quenchSlope β s E F D x σ| ^ p ∂ν.toMeasure ≤ B ^ p * (K * profile c r) := by
  let M := 2 * (s + 6 * β)
  have hM : 0 ≤ M := by positivity
  have hC := h.nonneg
  let q := Real.exp (c * 1 ^ (1/4 : ℝ))
  let K := (M * (4 * A.card * 7)) ^ (p - 1) * (M * (A.card * 7 * (C * q)))
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
  refine ⟨K, hK, fun F D B hFm hF hB x r hD hr hr' => ?_⟩
  obtain ⟨σ₀⟩ : Nonempty (SpinConfiguration N) := ν.toMeasure.nonempty_of_neZero
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hB σ₀)
  have he (σ : SpinConfiguration N) : quenchSlope β s E F D x σ =
      pairCov β s E σ (fun p => F (paint E p.1 p.2 (cover E σ))) (score β s E none x σ) := by
    simp only [quenchSlope, hD, mul_zero, integral_zero, zero_add]
  have hpaint (p : Tables) : Measurable fun σ => F (paint E p.1 p.2 (cover E σ)) :=
    hFm.comp ((Cut.Slope.continuous_paint_fixed E p).comp (Color.continuous_cover E)).measurable
  have h1 := h.cov_moment hβ (A := A) (S := star x) (B := B) (B' := M) (r := max (r - 1) 0)
    (f := fun σ p => F (paint E p.1 p.2 (cover E σ))) (g := fun σ => score β s E none x σ)
    (fun σ => Cut.Slope.reads_paint hF _) hpaint (fun σ p => hB _)
    (fun σ => reads_score β s E none x σ) (measurable_score β s E none x)
    (fun σ p => abs_score_le hβ hs E none x σ p) (le_max_right _ _) (fun a ha y hy => by
      refine max_le ?_ dist_nonneg
      have h2 := hr' a ha
      have h3 := dist_triangle a y x
      have h4 := dist_star hy
      rw [dist_comm x y] at h4
      linarith) hp
  simp only [he]
  refine h1.trans ?_
  have hcard : ((star x).card : ℝ) ≤ 7 := by exact_mod_cast card_star x
  have h2 : profile c (max (r - 1) 0) ≤ q * profile c r :=
    profile_shift h.rate.le hr (le_max_right _ _) zero_le_one
      (by linarith [le_max_left (r - 1) 0])
  have hP := profile_pos c r
  have h3 : (B * M * (4 * A.card * (star x).card)) ^ (p - 1) ≤
      B ^ (p - 1) * (M * (4 * A.card * 7)) ^ (p - 1) := by
    rw [← Real.mul_rpow h0 (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    have h8 : (4 * A.card * (star x).card : ℝ) ≤ 4 * A.card * 7 :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    exact (mul_le_mul_of_nonneg_left h8 (mul_nonneg h0 hM)).trans_eq (mul_assoc _ _ _)
  have h4 : B * M * (A.card * (star x).card * (C * profile c (max (r - 1) 0))) ≤
      B * (M * (A.card * 7 * (C * q))) * profile c r := by
    have h5 := mul_le_mul_of_nonneg_left h2 hC
    have h6 : (A.card : ℝ) * (star x).card * (C * profile c (max (r - 1) 0)) ≤
        A.card * 7 * (C * (q * profile c r)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)) h5
        (mul_nonneg hC (profile_pos _ _).le) (by positivity)
    refine (mul_le_mul_of_nonneg_left h6 (mul_nonneg h0 hM)).trans_eq ?_
    ring
  refine (mul_le_mul h3 h4 (by have := (profile_pos c (max (r - 1) 0)).le; positivity)
    (by positivity)).trans_eq ?_
  have h5 : B ^ (p - 1) * B = B ^ p := by
    rcases h0.eq_or_lt with hz | hz
    · rw [← hz, mul_zero, Real.zero_rpow (by linarith)]
    · conv_lhs => rw [← Real.rpow_one B]
      rw [← Real.rpow_mul hz.le, one_mul, ← Real.rpow_add hz, sub_add_cancel]
  rw [← h5]
  simp only [K]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
