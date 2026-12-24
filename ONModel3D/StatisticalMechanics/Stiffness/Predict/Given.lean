module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Observe
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic

/-! The conditional mean given the spins of a finite set, continuity/predict-ward.md,
lines 1–10. It reads only the observed spins, it is an orthogonal projection for
the Gibbs mean, and it is the Gibbs mean of the remaining graph in the field of
the observed spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function LayerBridge.Capacity
open LeeYang (prior mean covariance partition)
open Markov (spins rest core off vectors)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {S T : Finset V} {F G : (V → Spin N) → ℝ}

omit [DecidableEq V] in
theorem mean_sum {ι : Type*} (s : Finset ι) {F : ι → (V → Spin N) → ℝ} (hF : ∀ k, Continuous (F k)) :
    mean (spins J h) (fun σ => ∑ k ∈ s, F k σ) = ∑ k ∈ s, mean (spins J h) (F k) := by
  have hc (k : ι) : Continuous fun σ => F k σ * Real.exp (spins J h σ) :=
    (hF k).mul (Markov.continuous_spins J h).rexp
  simp only [mean, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => Mark.integrable_prior (hc k), Finset.sum_div]

/-- The conditional mean of `F` given the spins of `S`. -/
def given (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V) (F : (V → Spin N) → ℝ)
    (ξ : V → Spin N) : ℝ := Markov.moment J h S F ξ / Markov.moment J h S (fun _ => 1) ξ

theorem continuous_given (S : Finset V) (hF : Continuous F) : Continuous (given J h S F) :=
  (Markov.continuous_moment J h S hF).div₀ (Markov.continuous_moment J h S continuous_const)
    fun ξ => (Markov.moment_one_pos J h S ξ).ne'

omit [Fintype V] in
theorem splice_congr {ξ ξ' : V → Spin N} (he : ∀ x ∈ S, ξ x = ξ' x) (η : V → Spin N) :
    splice S η ξ = splice S η ξ' := by
  funext x
  by_cases hx : x ∈ S
  · simp [splice, hx, he x hx]
  · simp [splice, hx]

/-- The conditional mean reads only the observed spins. -/
theorem given_dependsOn (S : Finset V) (F : (V → Spin N) → ℝ) :
    DependsOn (given J h S F) (S : Set V) := fun ξ ξ' he => by
  simp only [given, Markov.moment, splice_congr he]

omit [Fintype V] in
theorem apply_splice (hG : DependsOn G (S : Set V)) (η ξ : V → Spin N) :
    G (splice S η ξ) = G ξ := hG fun x hx => by simp [splice, Finset.mem_coe.mp hx]

/-- A factor which reads only the observed spins leaves the conditional mean. -/
theorem given_mul (hG : DependsOn G (S : Set V)) (F : (V → Spin N) → ℝ) (ξ : V → Spin N) :
    given J h S (fun σ => G σ * F σ) ξ = G ξ * given J h S F ξ := by
  simp only [given, Markov.moment, apply_splice hG, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

theorem given_of_dependsOn (hG : DependsOn G (S : Set V)) (ξ : V → Spin N) :
    given J h S G ξ = G ξ := by
  have h1 := given_mul (J := J) (h := h) hG (fun _ => 1) ξ
  simp only [mul_one] at h1
  rw [h1, given, div_self (Markov.moment_one_pos J h S ξ).ne', mul_one]

theorem given_sum {ι : Type*} (s : Finset ι) {F : ι → (V → Spin N) → ℝ}
    (hF : ∀ k, Continuous (F k)) (ξ : V → Spin N) :
    given J h S (fun σ => ∑ k ∈ s, F k σ) ξ = ∑ k ∈ s, given J h S (F k) ξ := by
  have hs : Continuous fun η : V → Spin N => splice S η ξ :=
    (Markov.continuous_splice S).comp (continuous_id.prodMk continuous_const)
  have hc (k : ι) : Continuous fun η : V → Spin N =>
      F k (splice S η ξ) * Real.exp (spins J h (splice S η ξ)) :=
    ((hF k).comp hs).mul ((Markov.continuous_spins J h).comp hs).rexp
  simp only [given, Markov.moment, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => Mark.integrable_prior (hc k), Finset.sum_div]

theorem given_const_mul (c : ℝ) (F : (V → Spin N) → ℝ) (ξ : V → Spin N) :
    given J h S (fun σ => c * F σ) ξ = c * given J h S F ξ :=
  given_mul (G := fun _ => c) (fun _ _ _ => rfl) F ξ

/-- The conditional mean is the mean of the other sites in the field of the observed spins. -/
theorem given_eq_mean (hJ : ∀ x y, J x y = J y x) (S : Finset V) (F : (V → Spin N) → ℝ)
    (ξ : V → Spin N) : given J h S F ξ = mean (spins (off J (S : Set V)) (rest J h S (vectors ξ)))
      fun η => F (splice S η ξ) := by
  have hc : 0 < Real.exp (core J h S (vectors ξ)) := Real.exp_pos _
  have h1 (F : (V → Spin N) → ℝ) : Markov.moment J h S F ξ = Real.exp (core J h S (vectors ξ)) *
      ∫ η, F (splice S η ξ) * Real.exp (spins (off J (S : Set V)) (rest J h S (vectors ξ)) η)
        ∂prior V N := by
    rw [Markov.moment, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    dsimp only
    rw [spins, Markov.action_splice hJ, Real.exp_add, spins]
    ring
  rw [given, h1, h1, mul_div_mul_left _ _ hc.ne', mean, partition]
  simp only [one_mul]

/-- The Gibbs mean of a conditional mean, tested by a function of the observed spins. -/
theorem mean_mul_given (hG : Continuous G) (hGS : DependsOn G (S : Set V)) (hF : Continuous F) :
    mean (spins J h) (fun σ => G σ * given J h S F σ) = mean (spins J h) fun σ => G σ * F σ := by
  have h1 (ξ : V → Spin N) : Markov.moment J h S (fun σ => G σ * given J h S F σ) ξ =
      Markov.moment J h S (fun σ => G σ * F σ) ξ := by
    have h2 := (Markov.moment_one_pos J h S ξ).ne'
    have h3 (K : (V → Spin N) → ℝ) : Markov.moment J h S K ξ =
        given J h S K ξ * Markov.moment J h S (fun _ => 1) ξ := (div_mul_cancel₀ _ h2).symm
    rw [h3, h3 fun σ => G σ * F σ, given_mul hGS, given_mul hGS,
      given_of_dependsOn (given_dependsOn S F)]
  rw [mean, mean, ← Markov.integral_moment J h S (hG.fun_mul (continuous_given S hF)),
    ← Markov.integral_moment J h S (hG.fun_mul hF)]
  exact congrArg (· / _) (integral_congr_ae (ae_of_all _ h1))

theorem mean_given_mul (hG : Continuous G) (hGS : DependsOn G (S : Set V)) (hF : Continuous F) :
    mean (spins J h) (fun σ => given J h S F σ * G σ) = mean (spins J h) fun σ => F σ * G σ := by
  simpa only [mul_comm] using mean_mul_given (J := J) (h := h) hG hGS hF

/-- The pairing of two conditional means. -/
def overlap (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V) (F G : (V → Spin N) → ℝ) : ℝ :=
  mean (spins J h) fun σ => given J h S F σ * given J h S G σ

theorem overlap_eq (hF : Continuous F) (hG : Continuous G) :
    overlap J h S F G = mean (spins J h) fun σ => given J h S F σ * G σ :=
  mean_mul_given (continuous_given S hF) (given_dependsOn S F) hG

theorem overlap_comm (F G : (V → Spin N) → ℝ) : overlap J h S F G = overlap J h S G F := by
  simp only [overlap, mul_comm]

/-- The second moment of a conditional mean grows with the observed set. -/
theorem overlap_diff (hF : Continuous F) (hS : S ⊆ T) :
    mean (spins J h) (fun σ => (given J h T F σ - given J h S F σ) ^ 2) =
      overlap J h T F F - overlap J h S F F := by
  have hH := Markov.continuous_spins J h
  have cT := continuous_given (J := J) (h := h) T hF
  have cS := continuous_given (J := J) (h := h) S hF
  have hd : DependsOn (given J h S F) (T : Set V) :=
    (given_dependsOn S F).mono (Finset.coe_subset.mpr hS)
  have h1 : mean (spins J h) (fun σ => given J h T F σ * given J h S F σ) = overlap J h S F F := by
    rw [mean_given_mul cS hd hF, overlap_eq hF hF]
    simp only [mul_comm]
  have e (σ : V → Spin N) : (given J h T F σ - given J h S F σ) ^ 2 =
      given J h T F σ * given J h T F σ - (2 * (given J h T F σ * given J h S F σ) -
        given J h S F σ * given J h S F σ) := by ring
  have c1 : Continuous fun σ => 2 * (given J h T F σ * given J h S F σ) :=
    continuous_const.fun_mul (cT.fun_mul cS)
  simp only [e]
  rw [mean_sub _ (cT.fun_mul cT) (c1.fun_sub (cS.fun_mul cS)) hH, mean_sub _ c1 (cS.fun_mul cS) hH,
    mean_const_mul, h1]
  simp only [overlap]
  ring

theorem overlap_mono (hF : Continuous F) (hS : S ⊆ T) : overlap J h S F F ≤ overlap J h T F F := by
  have h1 := overlap_diff (J := J) (h := h) hF hS
  have h2 : 0 ≤ mean (spins J h) fun σ => (given J h T F σ - given J h S F σ) ^ 2 := by
    refine (mean_const (Markov.continuous_spins J h) 0).symm.trans_le
      (mean_mono (Markov.continuous_spins J h) continuous_const ?_ fun σ => sq_nonneg _)
    exact ((continuous_given T hF).fun_sub (continuous_given S hF)).fun_pow 2
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
