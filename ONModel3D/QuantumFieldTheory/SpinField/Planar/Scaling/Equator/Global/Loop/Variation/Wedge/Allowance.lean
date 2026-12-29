module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one common upper bound up to the end of the largest
window. The coefficient of each boundary term stays fixed when
choosing the size of the bulk error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def allowance (m : ℕ) : ℝ := (2*m+3)*8193

def endpoint (S : Finset Sweep.Site → ℝ) (m : ℕ) (a : ℝ) (l : ℕ) :=
  price S (a/2^m) + price S (a*2^l/2^m) + price S (a*2^l)

theorem allowance_pos (m : ℕ) : 0 < allowance m := by unfold allowance; positivity

variable {S : Finset Sweep.Site → ℝ} {M K V C r D ε : ℝ} {m N n : ℕ} {w : ℝ → ℝ}

theorem allowance_bound (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r)
    (hv : ∀ x ∈ Ioc 0 (r * 2^((m+1)*N+1)), budget S x ≤ V) (hn : n ≤ N) :
    let k := (m+1)*n
    run S (r/2^k) (2*k+1) ≤ ((n:ℝ)+1) * (allowance m*V) := by
  let k := (m+1)*n
  have hi := run_bound hs he hk hh (show 0 < r/2^k by positivity) (2*k+1)
  rw [upper_index] at hi
  have ht := hv (r * 2^(k+1)) ⟨by positivity,mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one_le_two (Nat.add_le_add_right
      (Nat.mul_le_mul_left (m+1) hn) 1)) hr.le⟩
  have hle : ((2*k+1:ℕ):ℝ) ≤ ((n:ℝ)+1)*(2*m+3) := by
    have h : ((2*k+1:ℕ):ℝ) ≤ ((2*k+m+2:ℕ):ℝ)+1 :=
      le_add_of_le_of_nonneg (by exact_mod_cast (show 2*k+1 ≤ 2*k+m+2 by omega)) zero_le_one
    exact h.trans (width m n)
  refine hi.trans ((mul_le_mul hle (mul_le_mul_of_nonneg_left ht (by norm_num))
    (mul_nonneg (by norm_num) (budget_nonneg hs he hk hh _)) (by positivity)).trans_eq ?_)
  unfold allowance
  ring

theorem allowance_step (hD : 0 ≤ D) (hε : 0 < ε) (hV : 0 ≤ V)
    (hr : 0 < r) (hv : ∀ x ∈ Ioc 0 (r * 2^((m+1)*N+1)), w x ≤ V)
    (hu : ∀ a > (0:ℝ), ∀ l : ℕ, run S a l ≤ ((l:ℝ)+1)*(D+ε*w (a*2^l)) +
      C * endpoint S m a l) (hn : n < N) :
    let k := (m+1)*n
    let a := r/2^(k+1)
    let l := 2*k+m+2
    run S a l ≤ ((n:ℝ)+1)*(allowance m*(D+ε*V)) + C*endpoint S m a l := by
  let k := (m+1)*n
  let a := r/2^(k+1)
  let l := 2*k+m+2
  have ha : 0 < a := by unfold a; positivity
  have hi : k+m+1 ≤ (m+1)*N+1 := by
    have h := Nat.mul_le_mul_left (m+1) hn
    rw [Nat.mul_succ] at h
    unfold k
    omega
  have ht := hv (a*2^l) ⟨by positivity,by
    rw [show a*2^l = r*2^(k+m+1) from outer_index r k m]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hi) hr.le⟩
  have hw : ((l:ℝ)+1) ≤ ((n:ℝ)+1)*allowance m :=
    (width m n).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) (by norm_num : (1:ℝ) ≤ 8193)) (by positivity))
  refine (hu a ha l).trans (add_le_add ?_ le_rfl)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hε.le))
    (by positivity : 0 ≤ (l:ℝ)+1)).trans (mul_le_mul_of_nonneg_right hw (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
