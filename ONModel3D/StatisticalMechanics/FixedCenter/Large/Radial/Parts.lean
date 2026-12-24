module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Reading

/-! Integration by parts in the length of one new site,
uniform-phase-diagram/arm/radial.md, lines 39–54. The vector field points along
one axis at the new site and vanishes at the largest length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
  {N : ℕ+} {a b : Fin N} {R : ℝ}

/-- One at an old site, the length at a new site. -/
def arm : I ⊕ P → C(P → ℝ, ℝ) := Sum.elim (fun _ => 1) fun p => ⟨fun t => t p, continuous_apply p⟩

omit [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] in
@[simp] theorem arm_old (i : I) (t : P → ℝ) : arm (Sum.inl i : I ⊕ P) t = 1 := rfl

omit [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] in
@[simp] theorem arm_new (p : P) (t : P → ℝ) : arm (Sum.inr p : I ⊕ P) t = t p := rfl

omit [Fintype I] [Fintype P] [DecidableEq I] in
theorem arm_update {j : I ⊕ P} {p : P} (h : j ≠ Sum.inr p) (t : P → ℝ) (r : ℝ) :
    arm j (Function.update t p r) = arm j t := by
  rcases j with i | q
  · rfl
  · rw [arm_new, arm_new, Function.update_of_ne fun he => h (congrArg _ he)]

/-- A polynomial of the lengths which vanishes at the largest length of one site. -/
def Closed (R : ℝ) (p : P) (φ : MvPolynomial P ℝ) : Prop := ∀ t : P → ℝ, t p = R → val φ t = 0

namespace Frame

variable (M : Frame I E P)

theorem gauss_axis (hN : 2 ≤ (N : ℕ)) (hR : 0 < R) (a c : Fin N) (p : P) {φ : MvPolynomial P ℝ}
    (hφ : Closed R p φ) {θ : C(P → ℝ, ℝ)} (hθ : ∀ t r, θ (Function.update t p r) = θ t)
    {f : Poly (I ⊕ P) N} (hf : Free (Sum.inr p) f) :
    gauss (N - 1) R (θ * (val (pderiv p φ) * (arm (Sum.inr p : I ⊕ P) *
      M.moment a (X (Sum.inr p, c) * f)) + val φ * (M.moment a (f * M.force a p c) -
        arm (Sum.inr p : I ⊕ P) * M.moment a (X (Sum.inr p, c) * f)))) = 0 := by
  let K := M.moment a (X (Sum.inr p, c) * f)
  let u (t : P → ℝ) (r : ℝ) := Function.update t p r
  refine gauss_eq_zero hR _ p (fun t r => θ t * (r ^ ((N : ℕ) - 1) *
    (val φ (u t r) * (K (u t r) * density (u t r))))) (fun t r => ?_) (fun t => ?_) fun t => ?_
  · have h1 := ((hasDerivAt_pow ((N : ℕ) - 1) r).fun_mul ((hasDerivAt_val φ t p r).fun_mul
      ((M.hasDerivAt_moment a (X (Sum.inr p, c) * f) t p r).fun_mul
        (hasDerivAt_density t p r)))).const_mul (θ t)
    refine h1.congr_deriv ?_
    have h2 := total_axis (c := c) (M.free_action a t p) (M.free_force a p p) hf r
    rw [show link (Sum.inr p) (M.force a p) = M.lean a p from rfl, ← action_update,
      show f * (M.force a p c - X (Sum.inr p, c) * M.lean a p) =
        f * M.force a p c - X (Sum.inr p, c) * f * M.lean a p by ring, total_sub] at h2
    obtain ⟨n, hn⟩ : ∃ n, (N : ℕ) - 1 = n + 1 := ⟨(N : ℕ) - 2, by omega⟩
    have hc : ((N : ℕ) : ℝ) - 1 = n + 1 := by
      have : (N : ℕ) = n + 2 := by omega
      rw [this]
      push_cast
      ring
    rw [hc] at h2
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply, hθ,
      arm_new, Function.update_self, moment_apply, hn, Nat.add_sub_cancel]
    push_cast
    linear_combination (θ t * val φ (Function.update t p r) * density (Function.update t p r) *
      r ^ n) * h2
  · rw [zero_pow (by omega), zero_mul, mul_zero]
  · rw [hφ _ (Function.update_self _ _ _), zero_mul, mul_zero, mul_zero]

theorem gauss_square (hR : 0 < R) (a b : Fin N) (p : P)
    {φ : MvPolynomial P ℝ} (hφ : Closed R p φ) :
    gauss (N - 1) R (val (pderiv p φ) * (arm (Sum.inr p : I ⊕ P) * arm (Sum.inr p : I ⊕ P) *
      M.moment a (pairing a b (Sum.inr p) (Sum.inr p))) + val φ * (arm (Sum.inr p : I ⊕ P) *
        M.moment a (X (Sum.inr p, a) * M.force a p a - X (Sum.inr p, b) * M.force a p b) -
          arm (Sum.inr p : I ⊕ P) * arm (Sum.inr p : I ⊕ P) *
            M.moment a (pairing a b (Sum.inr p) (Sum.inr p)))) = 0 := by
  let K := M.moment a (pairing a b (Sum.inr p) (Sum.inr p))
  let u (t : P → ℝ) (r : ℝ) := Function.update t p r
  have hN1 : (N : ℕ) - 1 + 1 = N := Nat.sub_add_cancel N.pos
  refine gauss_eq_zero hR _ p (fun t r => r ^ (N : ℕ) *
    (val φ (u t r) * (K (u t r) * density (u t r)))) (fun t r => ?_) (fun t => ?_) fun t => ?_
  · have h1 := (hasDerivAt_pow (N : ℕ) r).fun_mul ((hasDerivAt_val φ t p r).fun_mul
      ((M.hasDerivAt_moment a (pairing a b (Sum.inr p) (Sum.inr p)) t p r).fun_mul
        (hasDerivAt_density t p r)))
    refine h1.congr_deriv ?_
    have h2 := total_square (a := a) (b := b) (f := 1) (M.free_action a t p) (M.free_force a p p)
      (fun k => by simp) r
    rw [show link (Sum.inr p) (M.force a p) = M.lean a p from rfl, ← action_update, mul_one,
      show X (Sum.inr p, a) ^ 2 - X (Sum.inr p, b) ^ 2 =
        (pairing a b (Sum.inr p) (Sum.inr p) : Poly (I ⊕ P) N) by rw [pairing]; ring,
      one_mul, total_sub] at h2
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      arm_new, Function.update_self, moment_apply]
    have h3 : r ^ (N : ℕ) = r ^ ((N : ℕ) - 1) * r := by rw [← pow_succ, hN1]
    rw [h3]
    linear_combination (val φ (Function.update t p r) * density (Function.update t p r) *
      r ^ ((N : ℕ) - 1)) * h2
  · rw [zero_pow N.pos.ne', zero_mul]
  · rw [hφ _ (Function.update_self _ _ _), zero_mul, mul_zero]

/-- The first moment along the field times the length. -/
def mag (a : Fin N) (j : I ⊕ P) : C(P → ℝ, ℝ) := arm j * M.moment a (X (j, a))

/-- The difference of the second moments of the two axes times both lengths. -/
def dif (a b : Fin N) (j k : I ⊕ P) : C(P → ℝ, ℝ) :=
  arm j * arm k * M.moment a (pairing a b j k)

omit [DecidableEq I] [DecidableEq P] in
theorem dif_comm (a b : Fin N) (j k : I ⊕ P) : M.dif a b j k = M.dif a b k j := by
  rw [dif, dif, mul_comm (arm j), show pairing a b j k = (pairing a b k j : Poly (I ⊕ P) N) by
    rw [pairing, pairing]; ring]

theorem gauss_first (hN : 2 ≤ (N : ℕ)) (hR : 0 < R) (a : Fin N) (p : P) {φ : MvPolynomial P ℝ}
    (hφ : Closed R p φ) :
    gauss (N - 1) R (val (pderiv p φ) * M.mag a (Sum.inr p) + val φ *
      (M.strength p • (M.mag a (Sum.inl (M.left p)) + M.mag a (Sum.inl (M.right p))) +
        M.pull • M.moment a 1 - M.mag a (Sum.inr p))) = 0 := by
  have h := M.gauss_axis hN hR a a p hφ (θ := 1) (fun _ _ => rfl) (f := 1) fun k => by simp
  refine Eq.trans (congrArg _ (ContinuousMap.ext fun t => ?_)) h
  have h1 : M.moment a (1 * M.force a p a) =
      M.strength p • (M.moment a (X (Sum.inl (M.left p), a)) +
        M.moment a (X (Sum.inl (M.right p), a))) + M.pull • M.moment a 1 := by
    rw [one_mul, force, ite_eq_left rfl, moment_add, moment_C_mul, moment_add,
      ← mul_one (C M.pull : Poly (I ⊕ P) N), moment_C_mul]
  rw [h1]
  simp only [mag, mul_one, one_mul, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, arm_old]

theorem gauss_second (hN : 2 ≤ (N : ℕ)) (hR : 0 < R) (hab : a ≠ b) (p : P) (j : I ⊕ P)
    {φ : MvPolynomial P ℝ} (hφ : Closed R p φ) :
    gauss (N - 1) R (val (pderiv p φ) * M.dif a b (Sum.inr p) j + val φ *
      (M.strength p • (M.dif a b (Sum.inl (M.left p)) j + M.dif a b (Sum.inl (M.right p)) j) +
        M.pull • M.mag a j - M.dif a b (Sum.inr p) j)) = 0 := by
  by_cases hj : j = Sum.inr p
  · subst hj
    refine Eq.trans (congrArg _ (ContinuousMap.ext fun t => ?_)) (M.gauss_square hR a b p hφ)
    have h1 : X (Sum.inr p, a) * M.force a p a - X (Sum.inr p, b) * M.force a p b =
        C (M.strength p) * (pairing a b (Sum.inl (M.left p)) (Sum.inr p) +
          pairing a b (Sum.inl (M.right p)) (Sum.inr p)) + C M.pull * X (Sum.inr p, a) := by
      rw [force, force, ite_eq_left rfl, ite_eq_right hab.symm, pairing, pairing]
      ring
    rw [h1, moment_add, moment_C_mul, moment_C_mul, moment_add]
    simp only [mag, dif, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.sub_apply, ContinuousMap.smul_apply, arm_old, smul_eq_mul]
    ring
  · have hf (c : Fin N) : Free (Sum.inr p) (X (j, c) : Poly (I ⊕ P) N) := free_X hj c
    have ha := M.gauss_axis hN hR a a p hφ (arm_update hj) (hf a)
    have hb := M.gauss_axis hN hR a b p hφ (arm_update hj) (hf b)
    have h := congrArg₂ (· - ·) ha hb
    rw [sub_zero, ← map_sub] at h
    refine Eq.trans (congrArg _ (ContinuousMap.ext fun t => ?_)) h
    have h1 : X (j, a) * M.force a p a =
        C (M.strength p) * (X (Sum.inl (M.left p), a) * X (j, a) +
          X (Sum.inl (M.right p), a) * X (j, a)) + C M.pull * X (j, a) := by
      rw [force, ite_eq_left rfl]
      ring
    have h2 : X (j, b) * M.force a p b =
        C (M.strength p) * (X (Sum.inl (M.left p), b) * X (j, b) +
          X (Sum.inl (M.right p), b) * X (j, b)) := by
      rw [force, ite_eq_right hab.symm]
      ring
    rw [h1, h2]
    simp only [mag, dif, pairing, moment_add, moment_sub, moment_C_mul, ContinuousMap.add_apply,
      ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, arm_old,
      smul_eq_mul]
    ring

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
