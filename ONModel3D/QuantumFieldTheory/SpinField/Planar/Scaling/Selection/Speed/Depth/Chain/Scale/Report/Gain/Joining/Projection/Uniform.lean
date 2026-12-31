module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Truncate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radius and all constants in the posterior estimates are
chosen before the word laws. The inner cutoff is a quarter of
the smaller prediction radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

variable {X : Type} [Fintype X] {u : Marginals X} {f : ∀ n, Word X n → ℝ}
    {n N a k L₀ : ℕ} {c C d D M : ℝ}

def start (L₀ : ℕ) := max 64 (4*L₀)
def slope (k : ℕ) (c d : ℝ) := min (c/k) (d/k/8)
def cost (M C D : ℝ) := M + (8*M*(1+C)+6*(1+2*M)*(1+D))

theorem slope_pos (hk : 0 < k) (hc : 0 < c) (hd : 0 < d) :
    0 < slope k c d := by unfold slope; positivity

theorem cost_bound (hM : 0 < M) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    M ≤ cost M C D := by
  unfold cost
  exact le_add_of_nonneg_right (by positivity)

theorem uniform_error (hM : 0 < M) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hk : 0 < k) (hd : 0 < d) (hn : 64 ≤ n) :
    8*M*((1+C)*exp (-(c/k*n))) + 6 * loss k (n/4) M d D ≤
      cost M C D * exp (-(slope k c d*n)) := by
  have he : slope k c d*n ≤ c/k*n :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have hv : (n:ℝ) ≤ 8*((n/4:ℕ):ℝ) := by exact_mod_cast (show n ≤ 8*(n/4) by omega)
  have hg : slope k c d*n ≤ d/k*((n/4:ℕ):ℝ) := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ d/k by positivity)]
  unfold loss cost
  rw [add_mul M]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [add_mul (8*M*(1+C)),mul_assoc (8*M),mul_assoc (6*(1+2*M)),mul_assoc 6]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he)) (by positivity))
      (by positivity)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hg)) (by positivity))
          (by positivity)) (by positivity))

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S y, 0 < entries q S y} {b : X → A}

theorem Tails.uniform (h : Tails u f M d D L₀)
    (hM : 0 < M) (hD : 0 ≤ D) (hC : 0 ≤ C) (hd : 0 < d)
    (hk : 2 ≤ k) (hh : Homogeneous q) (hu : Coherent u)
    (hp : ∀ n, Image (u n) (Meet.Taylor.table q hq (box n)) (terminal b))
    (hs : ∀ {a n N : ℕ} (hn : n ≤ N), 2*a+32 ≤ n →
      Balance.Shield (u N) b a (box_subset hn) (C*exp (-(c*n))))
    (ha : start L₀ ≤ n) (hn : n ≤ N) :
    NormLE q k (cost M C D * exp (-(slope k c d*n)))
      (prediction u b hq f N - prediction u b hq f n) := by
  unfold start at ha
  have hk' : 0 < k := by omega
  exact (h.compare hM hD hC hk' hh hu hp (a := n/4) (by omega) (by omega)
    hn (hs hn (by omega))).mono (uniform_error hM hC hD hk' hd (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
