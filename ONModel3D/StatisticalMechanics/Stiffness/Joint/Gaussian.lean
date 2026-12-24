module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Closure
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue

/-! The moments of the joint field are those of a centered Gaussian variable. Scale
the current by `s` and differentiate. The contraction rule of the current turns the
derivative of a moment into the derivative of the variance times a lower moment, so
the Gaussian recursion propagates from the spin alone at `s = 0`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} {S : System 𝒜 κ c m}

private theorem move_factor (a x y : 𝒜) (n : ℕ) (s : ℝ) : a * (s • x + y)^(n+1) =
    s • (a * x * (s • x + y)^n) + a * y * (s • x + y)^n := by
  simp only [Algebra.smul_def]
  ring

/-- Derivative of a moment along a line of observables. -/
theorem hasDerivAt_moment (a x y : 𝒜) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => S.mean (a * (s • x + y)^n))
      (n * S.mean (a * x * (s • x + y)^(n-1))) s := by
  induction n generalizing a with
  | zero => simpa using hasDerivAt_const s (S.mean a)
  | succ n ih =>
    have he (s : ℝ) : S.mean (a * (s • x + y)^(n+1)) =
        s * S.mean (a * x * (s • x + y)^n) + S.mean (a * y * (s • x + y)^n) := by
      rw [move_factor, map_add, map_smul, smul_eq_mul]
    simp only [he]
    have h := ((hasDerivAt_id s).mul (ih (a * x))).add (ih (a * y))
    refine h.congr_deriv ?_
    rcases n with _ | n
    · simp
    · have h1 : S.mean (a * x * (s • x + y)^(n+1)) =
          s * S.mean (a * x * x * (s • x + y)^n) + S.mean (a * y * x * (s • x + y)^n) := by
        rw [move_factor, map_add, map_smul, smul_eq_mul, mul_right_comm a x y]
      simp only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, one_mul] at h1 ⊢
      linear_combination (n + 1 : ℝ) * (-h1)

variable (hp : PairFactors S) {u : Fin 3 → RealTest} (hu : Compact u) {f : RealTest}
  (hf : HasCompactSupport (⇑f))

/-- The joint test with a scaled current. -/
private def line (u : Fin 3 → RealTest) (f : RealTest) (s : ℝ) : Test := s • cur u + spin f

include hu hf in
private theorem compact_line (s : ℝ) : Compact (line u f s) := by
  intro a
  have h (g : RealTest) (hg : HasCompactSupport (⇑g)) (k : RealTest)
      (hk : HasCompactSupport (⇑k)) : HasCompactSupport (⇑(s • g + k)) :=
    (hg.smul_left (f := fun _ => s)).add hk
  cases a with
  | none =>
    refine h _ HasCompactSupport.zero _ ?_
    simpa only [spin_none] using hf
  | some i =>
    refine h _ (hu i) _ ?_
    rw [spin_some]
    exact HasCompactSupport.zero

private theorem field_line (s : ℝ) :
    S.field (line u f s) = s • S.field (cur u) + S.field (spin f) := by
  rw [line, map_add, map_smul]

include hu hf in
theorem mean_line (s : ℝ) : S.mean (s • S.field (cur u) + S.field (spin f)) = 0 := by
  rw [map_add, map_smul, current_mean hu, S.spin_mean f hf, smul_zero, add_zero]

include hp hu hf in
/-- The Gaussian recursion for every scale of the current. -/
theorem line_recursion (n : ℕ) (s : ℝ) :
    S.mean ((s • S.field (cur u) + S.field (spin f))^(n+2)) =
      (n+1 : ℝ) * S.mean ((s • S.field (cur u) + S.field (spin f))^2) *
        S.mean ((s • S.field (cur u) + S.field (spin f))^n) := by
  induction n using Nat.strong_induction_on generalizing s with | _ n ih
  let x := S.field (cur u)
  let y := S.field (spin f)
  let M (k : ℕ) (s : ℝ) : ℝ := S.mean ((s • x + y)^k)
  let q (s : ℝ) : ℝ := S.mean (x * (s • x + y))
  have hM (k : ℕ) (s : ℝ) : HasDerivAt (M k) (k * S.mean (x * (s • x + y)^(k-1))) s := by
    simpa only [one_mul] using hasDerivAt_moment (S := S) 1 x y k s
  have hr (k : ℕ) (s : ℝ) : S.mean (x * (s • x + y)^(k+1)) = (k+1 : ℕ) * q s * M k s := by
    have h := current_recursion hp hu (compact_line hu hf s) k
    rwa [field_line] at h
  have hx : S.mean x = 0 := current_mean hu
  have h1 (s : ℝ) : HasDerivAt (fun s => M (n+2) s - (n+1 : ℝ) * M 2 s * M n s) 0 s := by
    refine ((hM (n+2) s).sub (((hM 2 s).const_mul (n+1 : ℝ)).mul (hM n s))).congr_deriv ?_
    have h2 : S.mean (x * (s • x + y)^(n+2-1)) = (n+1 : ℕ) * q s * M n s := hr n s
    have h3 : S.mean (x * (s • x + y)^(2-1)) = q s := by simp [q]
    rw [h2, h3]
    rcases n with _ | _ | n
    · simp
      ring
    · have h4 : M 1 s = 0 := by
        simp only [M, pow_one]
        exact mean_line hu hf s
      have h5 : S.mean (x * (s • x + y)^(0+1-1)) = 0 := by simp [hx]
      rw [h4, h5]
      ring
    · have h4 : S.mean (x * (s • x + y)^(n+1+1-1)) = (n+1 : ℕ) * q s * M n s := hr n s
      have h5 : M (n+1+1) s = (n+1 : ℝ) * M 2 s * M n s := ih n (by omega) s
      rw [h4, h5]
      push_cast
      ring
  have h6 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) s 0
  have h7 : M (n+2) 0 - (n+1 : ℝ) * M 2 0 * M n 0 = 0 := by
    simp only [M, zero_smul, zero_add]
    exact sub_eq_zero.mpr (S.spin_gaussian f hf n)
  exact sub_eq_zero.mp (h6.trans h7)

include hp in
/-- Every joint field is centered and its moments obey the Gaussian recursion. -/
theorem gaussian_recursion {v : Test} (hv : Compact v) : S.mean (S.field v) = 0 ∧ ∀ n : ℕ,
    S.mean (S.field v ^ (n+2)) =
      (n+1 : ℝ) * S.mean (S.field v ^ 2) * S.mean (S.field v ^ n) := by
  have h : S.field v = (1 : ℝ) • S.field (cur fun i => v (some i)) + S.field (spin (v none)) := by
    rw [one_smul, ← map_add, ← eq_cur_add_spin]
  rw [h]
  exact ⟨mean_line (fun i => hv (some i)) (hv none) 1,
    fun n => line_recursion hp (fun i => hv (some i)) (hv none) n 1⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System
end
