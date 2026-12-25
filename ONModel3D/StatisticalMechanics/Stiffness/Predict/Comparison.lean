module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Mean
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Order
import Mathlib.Tactic

/-! The covariance bound for real Gaussian vectors with quadratic factors,
continuity/real-wick.md, lines 38–49. The moments of both copies are matchings
of real weights, and the covariance may be a limit of sums of nonnegative
rank-one matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function Filter FixedCenter.Large.Wick
open scoped ComplexConjugate Topology

variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {S : Finset τ} {i j : τ} {u : τ → κ → ℝ} {b : τ → κ → ℝ} {C : τ → τ → ℝ}

/-- The moments of both copies for one choice of the signs, with the vector
means `b` and the covariance `C` times the identity. -/
def pairing (S : Finset τ) (u b : τ → κ → ℝ) (C : τ → τ → ℝ) (σ : τ → κ → ℤˣ) :
    Finset (τ ⊕ τ) → ℝ :=
  double (fun a => read (reading S u σ) b a)
    fun a a' => C a a' * ∑ k, reading S u σ a k * reading S u σ a' k

/-- The averaged moments of both copies. -/
def moments (S : Finset τ) (u b : τ → κ → ℝ) (C : τ → τ → ℝ) (X : Finset (τ ⊕ τ)) : ℝ :=
  avg fun σ => pairing S u b C σ X

omit [Fintype τ] [DecidableEq κ] in
theorem state_real (L : List (τ → ℝ)) (σ : τ → κ → ℤˣ) (X : Finset (τ ⊕ τ)) :
    state (reading S u) (fun a k => b a k) (fun _ _ _ _ => 0) (cross (reading S u) L) σ X =
      (pairing S u b (blend L) σ X : ℂ) := by
  let R := cross (reading S u) L σ
  have hc : ∀ s t : τ ⊕ τ, R (base s) (base t) = R (base t) (base s) := fun s t => by
    simp only [R, cross, blend_comm L (base s), mul_comm (reading S u σ (base s) _)]
  have h := matching_map (b := fun s : τ ⊕ τ => read (reading S u σ) b (base s))
    Complex.ofRealHom hc X
  have hp (a : τ) : pull (lifted (reading S u σ)) (fun a k => (b a k : ℂ)) a =
      (read (reading S u σ) b a : ℂ) := by simp [pull, lifted, read]
  have h1 : mirror (pull (lifted (reading S u σ)) fun a k => (b a k : ℂ)) =
      fun s => Complex.ofRealHom (read (reading S u σ) b (base s)) := by
    funext s
    rcases s with s | s <;> simp [mirror, hp, base]
  have h2 : bridge (fun a a' => (R a a' : ℂ) + lift (lifted (reading S u σ))
      (fun _ _ _ _ => 0) a a') R = fun s t => Complex.ofRealHom (R (base s) (base t)) := by
    funext s t
    rcases s with s | s <;> rcases t with t | t <;> simp [bridge, base, lift]
  rw [state, form, h1, h2, h]
  rfl

/-- The covariance bound for a finite sum of nonnegative rank-one matrices. -/
theorem moments_blend_le [Nonempty κ] (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j)
    (hu : ∀ a, ∑ k, u a k ^ 2 ≤ 1) {L : List (τ → ℝ)} (hL : ∀ y ∈ L, ∀ a, 0 ≤ y a)
    (hF : 0 < moments S u b (blend L) (S.disjSum S)) :
    moments S u b (blend L) (S.disjSum S) *
      (moments S u b (blend L) ((insert i S).disjSum (insert j S)) +
        moments S u b (blend L) (S.disjSum (insert i (insert j S))) -
          trail (fun a a' => 2 * blend L a a') j
            (fun T => moments S u b (blend L) (T.disjSum T)) S i) ≤
      2 * (moments S u b (blend L) (S.disjSum (insert i S)) *
        moments S u b (blend L) (S.disjSum (insert j S))) := by
  set F := moments S u b (blend L) (S.disjSum S) with hFd
  set U := moments S u b (blend L) (S.disjSum (insert i S)) with hUd
  set V := moments S u b (blend L) (S.disjSum (insert j S)) with hVd
  let p := state (reading S u) (fun a k => (b a k : ℂ)) (fun _ _ _ _ => 0)
    (cross (reading S u) L)
  have hp (σ : τ → κ → ℤˣ) (X) : (p σ X).re = pairing S u b (blend L) σ X := by
    simp only [p, state_real, Complex.ofReal_re]
  have hr : residue S i (U / F) p = 0 := by
    change avg (fun σ => (p σ _).re - U / F * (p σ _).re) = 0
    simp only [hp, sub_eq_add_neg, ← neg_mul]
    rw [avg_add, avg_const_mul]
    change U + -(U / F) * F = 0
    field_simp
    ring
  have h := surplus_nonpos hi hj hij (fun a k => abs_le_one_of_sum (hu a) k) hu (U / F) hL _ hr
  have e : surplus (fun a a' => 2 * blend L a a') S i j (U / F) p =
      moments S u b (blend L) ((insert i S).disjSum (insert j S)) +
        moments S u b (blend L) (S.disjSum (insert i (insert j S))) - 2 * (U / F) * V -
          trail (fun a a' => 2 * blend L a a') j
            (fun T => moments S u b (blend L) (T.disjSum T)) S i := by
    change avg (fun σ => (p σ _ + p σ _).re - 2 * (U / F) * (p σ _).re) -
      trail _ j (fun T => avg fun σ => (p σ (T.disjSum T)).re) S i = _
    simp only [Complex.add_re, hp, sub_eq_add_neg (_ + _), ← neg_mul]
    rw [avg_add, avg_add, avg_const_mul]
    simp only [hVd, moments]
    ring
  rw [e] at h
  have h1 := mul_le_mul_of_nonneg_left h hF.le
  have h2 : F * (2 * (U / F) * V) = 2 * (U * V) := by
    field_simp
  rw [mul_zero, mul_sub, mul_sub, h2] at h1
  rw [mul_sub]
  linarith

theorem tendsto_moments {L : ℕ → List (τ → ℝ)}
    (hC : ∀ a a', Tendsto (fun n => blend (L n) a a') atTop (𝓝 (C a a'))) (X : Finset (τ ⊕ τ)) :
    Tendsto (fun n => moments S u b (blend (L n)) X) atTop (𝓝 (moments S u b C X)) := by
  refine (tendsto_finsetSum _ fun σ _ => ?_).div_const _
  exact tendsto_matching (b' := fun _ s => read (reading S u σ) b (base s))
    (Q' := fun n s t => blend (L n) (base s) (base t) *
      ∑ k, reading S u σ (base s) k * reading S u σ (base t) k)
    (fun _ => tendsto_const_nhds) (fun s t => (hC _ _).mul_const _) X

/-- The covariance bound for a limit of such matrices. -/
theorem moments_le [Nonempty κ] (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j)
    (hu : ∀ a, ∑ k, u a k ^ 2 ≤ 1) {L : ℕ → List (τ → ℝ)} (hL : ∀ n, ∀ y ∈ L n, ∀ a, 0 ≤ y a)
    (hC : ∀ a a', Tendsto (fun n => blend (L n) a a') atTop (𝓝 (C a a')))
    (hF : 0 < moments S u b C (S.disjSum S)) :
    moments S u b C (S.disjSum S) * (moments S u b C ((insert i S).disjSum (insert j S)) +
        moments S u b C (S.disjSum (insert i (insert j S))) -
          trail (fun a a' => 2 * C a a') j (fun T => moments S u b C (T.disjSum T)) S i) ≤
      2 * (moments S u b C (S.disjSum (insert i S)) * moments S u b C (S.disjSum (insert j S))) := by
  have hd (X) : Tendsto (fun n => moments S u b (blend (L n)) X) atTop (𝓝 (moments S u b C X)) :=
    tendsto_moments hC X
  refine le_of_tendsto_of_tendsto ((hd _).mul (((hd _).add (hd _)).sub (tendsto_trail
    (fun s t => (hC s t).const_mul 2) (fun T => hd _) j S i))) (((hd _).mul (hd _)).const_mul 2) ?_
  filter_upwards [(hd (S.disjSum S)).eventually (lt_mem_nhds hF)] with n hn
  exact moments_blend_le hi hj hij hu (hL n) hn

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
