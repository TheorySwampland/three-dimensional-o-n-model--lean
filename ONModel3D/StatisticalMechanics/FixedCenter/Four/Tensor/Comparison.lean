module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Mean

/-! Identify the states with real matchings, then center the distinguished
linear reading by the ratio of its first moment to the unmarked moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Filter Large.Wick
open Stiffness.Predict (read reading avg dot)
open scoped ComplexConjugate Topology

variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {S : Finset τ} {i j : τ} {u b : τ → κ → ℝ}
  {G : τ × κ → τ × κ → ℝ} {C : τ → τ → ℝ}

open Stiffness.Predict (state lift lifted pull residue surplus abs_le_one_of_sum
  avg_add avg_const_mul)

omit [Fintype τ] [DecidableEq κ] in
theorem state_real (L : List (Column τ κ)) (σ : τ → κ → ℤˣ) (X : Finset (τ ⊕ τ)) :
    state (reading S u) (fun a k => b a k) (fun _ _ _ _ => 0) (cross (reading S u) L) σ X =
      (pairing S u b (kernel L) σ X : ℂ) := by
  let R := cross (reading S u) L σ
  have hc : ∀ s t : τ ⊕ τ, R (base s) (base t) = R (base t) (base s) := fun s t =>
    cross_comm L σ (base s) (base t)
  have h := matching_map (b := fun s : τ ⊕ τ => read (reading S u σ) b (base s))
    Complex.ofRealHom hc X
  have hp (a : τ) : pull (lifted (reading S u σ)) (fun a k => (b a k : ℂ)) a =
      (read (reading S u σ) b a : ℂ) := by simp [pull, lifted, Stiffness.Predict.read]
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

/-- The covariance bound for a finite list of block columns. -/
theorem moments_kernel_le [Nonempty κ] (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j)
    (hu : ∀ a, ∑ k, u a k ^ 2 ≤ 1) (L : List (Column τ κ))
    (hF : 0 < moments S u b (kernel L) (S.disjSum S)) :
    moments S u b (kernel L) (S.disjSum S) *
      (moments S u b (kernel L) ((insert i S).disjSum (insert j S)) +
        moments S u b (kernel L) (S.disjSum (insert i (insert j S))) -
          trail (fun a a' => 2 * price L a a') j
            (fun T => moments S u b (kernel L) (T.disjSum T)) S i) ≤
      2 * (moments S u b (kernel L) (S.disjSum (insert i S)) *
        moments S u b (kernel L) (S.disjSum (insert j S))) := by
  set F := moments S u b (kernel L) (S.disjSum S) with hFd
  set U := moments S u b (kernel L) (S.disjSum (insert i S)) with hUd
  set V := moments S u b (kernel L) (S.disjSum (insert j S)) with hVd
  let p := state (reading S u) (fun a k => (b a k : ℂ)) (fun _ _ _ _ => 0)
    (cross (reading S u) L)
  have hp (σ : τ → κ → ℤˣ) (X) : (p σ X).re = pairing S u b (kernel L) σ X := by
    simp only [p, state_real, Complex.ofReal_re]
  have hr : residue S i (U / F) p = 0 := by
    change avg (fun σ => (p σ _).re - U / F * (p σ _).re) = 0
    simp only [hp, sub_eq_add_neg, ← neg_mul]
    rw [avg_add, avg_const_mul]
    change U + -(U / F) * F = 0
    field_simp
    ring
  have h := surplus_nonpos hi hj hij (fun a k => abs_le_one_of_sum (hu a) k) hu (U / F) L _ hr
  have e : surplus (fun a a' => 2 * price L a a') S i j (U / F) p =
      moments S u b (kernel L) ((insert i S).disjSum (insert j S)) +
        moments S u b (kernel L) (S.disjSum (insert i (insert j S))) - 2 * (U / F) * V -
          trail (fun a a' => 2 * price L a a') j
            (fun T => moments S u b (kernel L) (T.disjSum T)) S i := by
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

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
