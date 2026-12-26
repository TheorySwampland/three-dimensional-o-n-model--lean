module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Temporal
import Mathlib.Tactic

/-! Removing the time and space linear terms and the complete quadratic
variation leaves a remainder with a small quadratic part and a cubic part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Elliptic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def coefficient (f : Scalar ι) (V : Vector ι) (s : ℝ) (x : State ι) (i j : ι) : ℝ :=
  hess f s x i j / 2 - jac V s x i j

def remainder (f : Scalar ι) (V : Vector ι) (s Δ : ℝ) (x y : State ι) : ℝ :=
  f (s + Δ) (x + y) - f s x - Δ * dt f s x -
    (∑ i, grad f s x i * y i) -
    (∑ i, (V (s + Δ) (x + y) i - V s x i) * y i) -
    quad (coefficient f V s x) y

theorem quad_coefficient (f : Scalar ι) (V : Vector ι) (s : ℝ) (x y : State ι) :
    quad (coefficient f V s x) y = quad (hess f s x) y / 2 - quad (jac V s x) y := by
  simp only [quad, coefficient, sub_mul, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def small (d : ℝ) := 1 + 2 * d ^ 2

def large (d C K : ℝ) := K + d * C + 2 * d ^ 2 * K

def envelope (a c Δ r : ℝ) := a * (Δ + r ^ 2) + c * (Δ ^ 2 + Δ * r + r ^ 3)

private theorem collect {ε K C Δ d r : ℝ} (he : 0 < ε) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hΔ : 0 ≤ Δ) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    (ε + K * (Δ + r)) * Δ + d ^ 2 * ((ε + K * r) * r ^ 2) +
      d * ((C * Δ + d * ((ε + K * r) * r)) * r) ≤
        envelope (small d * ε) (large d C K) Δ r := by
  unfold envelope small large
  rw [← sub_nonneg]
  ring_nf
  positivity

variable {b s Δ C ε K : ℝ} {f : Scalar ι} {V : Vector ι}
  (h : Control b f V C) (m : Modulus b f V ε K) (hs : s ∈ slab b)
  (ht : s + Δ ∈ slab b) (hΔ : 0 ≤ Δ) (x y : State ι)
include h m hs ht hΔ

theorem remainder_bound :
    |remainder f V s Δ x y| ≤
      envelope (small (Fintype.card ι) * ε) (large (Fintype.card ι) C K) Δ ‖y‖ := by
  let e₁ := f (s + Δ) (x + y) - f s (x + y) - Δ * dt f s x
  let e₂ := f s (x + y) - f s x - (∑ i, grad f s x i * y i) - quad (hess f s x) y / 2
  let e₃ (i : ι) := (V (s + Δ) (x + y) i - V s x i - ∑ j, jac V s x i j * y j) * y i
  have he : remainder f V s Δ x y = e₁ + e₂ - ∑ i, e₃ i := by
    rw [remainder, quad_coefficient]
    simp only [e₁, e₂, e₃, quad, sub_mul, Finset.sum_sub_distrib]
    ring
  have h₁ := temporal_scalar h m hs ht hΔ x y
  have h₂ := second_order (h.space s hs) x y m.pos m.nonneg (fun z => m.second s hs x z)
  have h₃ (i : ι) : |e₃ i| ≤
      (C * Δ + (Fintype.card ι : ℝ) * ((ε + K * ‖y‖) * ‖y‖)) * ‖y‖ := by
    unfold e₃
    rw [abs_mul]
    have hv := field_remainder h m hs ht hΔ x y i
    exact mul_le_mul hv (coordinate_le y i) (abs_nonneg _) ((abs_nonneg _).trans hv)
  rw [he]
  refine (abs_sub _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add h₁ h₂)) (abs_sum_bound h₃)) ?_)
  exact collect m.pos m.nonneg h.nonneg hΔ (Nat.cast_nonneg _) (norm_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
