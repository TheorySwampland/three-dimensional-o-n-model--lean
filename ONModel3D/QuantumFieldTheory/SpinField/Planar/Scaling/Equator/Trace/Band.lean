module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! Positive finite spectral sums and removal of the heat factor
on bounded energy intervals. No uniform control of test vectors as
the spatial cutoff is removed is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Filter
open scoped Topology

structure Band where
  n : ℕ
  energy : Fin n → ℝ
  positive : ∀ i, 0 ≤ energy i
  vacuum : Fin n → ℝ

namespace Band

variable (b : Band)

def heat : ℝ := ∑ i, Real.exp (-b.energy i) * (b.vacuum i) ^ 2

def read (v : Fin b.n → ℝ) : ℝ := ∑ i, v i * b.vacuum i

theorem heat_nonneg : 0 ≤ b.heat :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem bound {L C : ℝ} {v : Fin b.n → ℝ} (hn : ∑ i, v i ^ 2 ≤ C)
    (hs : ∀ i, L < b.energy i → v i = 0) :
    (b.read v) ^ 2 ≤ C * Real.exp L * b.heat := by
  let f (i : Fin b.n) := Real.exp (b.energy i / 2) * v i
  let g (i : Fin b.n) := Real.exp (-(b.energy i / 2)) * b.vacuum i
  have he : ∑ i, f i * g i = b.read v := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show f i * g i =
      (Real.exp (b.energy i / 2) * Real.exp (-(b.energy i / 2))) *
        (v i * b.vacuum i) by dsimp [f, g]; ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hg : ∑ i, g i ^ 2 = b.heat := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [g]
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
      show -(b.energy i / 2) + -(b.energy i / 2) = -b.energy i by ring]
  have hf : ∑ i, f i ^ 2 ≤ C * Real.exp L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : b.energy i ≤ L
    · dsimp only [f]
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi) (sq_nonneg _)
    · simp [f, hs i (lt_of_not_ge hi)]
  rw [← he, ← hg]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
    (mul_le_mul_of_nonneg_right hf (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Band

/-- First refine the mesh at fixed cutoff, then remove the cutoff.
At each fixed accuracy the finite energy bound and test norm can
depend on the cutoff. They are uniform in the refinement. -/
def Approximates (b : ℕ → Band) (r : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∃ L C : ℝ, ∀ᶠ j in atTop,
    ∃ v : Fin (b j).n → ℝ, (∑ i, v i ^ 2) ≤ C ∧
      (∀ i, L < (b j).energy i → v i = 0) ∧ |r s j - (b j).read v| ≤ ε

variable {b : ℕ → Band} {r : ℕ → ℕ → ℝ}

theorem Approximates.subseq (h : Approximates b r) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Approximates (b ∘ k) (fun s => r s ∘ k) := by
  intro ε hε
  filter_upwards [h ε hε] with s hs
  obtain ⟨L, C, hv⟩ := hs
  exact ⟨L, C, hk.eventually hv⟩

theorem Approximates.tendsto (h : Approximates b r)
    (hh : Tendsto (fun j => (b j).heat) atTop (𝓝 0)) :
    Tendsto (Function.uncurry r) (atTop.curry atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [h _ (half_pos hε)] with s hs
  obtain ⟨L, C, hv⟩ := hs
  have ht : Tendsto (fun j => C * Real.exp L * (b j).heat) atTop (𝓝 0) := by
    simpa only [mul_zero] using hh.const_mul (C * Real.exp L)
  filter_upwards [hv, ht.eventually_lt_const (sq_pos_of_pos (half_pos hε))] with j hj hj'
  obtain ⟨v, hn, he, hr⟩ := hj
  have hc := ((b j).bound hn he).trans_lt hj'
  have ha : |(b j).read v| < ε / 2 :=
    (sq_lt_sq₀ (abs_nonneg _) (half_pos hε).le).mp (by rwa [sq_abs])
  rw [Real.dist_eq, sub_zero, Function.uncurry_apply_pair]
  rw [← sub_add_cancel (r s j) ((b j).read v)]
  exact lt_of_le_of_lt (abs_add_le _ _)
    ((add_lt_add_of_le_of_lt hr ha).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
