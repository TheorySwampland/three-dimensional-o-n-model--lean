module

public import UniqueCFT.Lattice.Report.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional variance of the private letter draws. The marks
need only take values in the closed unit interval about zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw

open UniqueCFT.Report (Law)

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    (p : I → Law A) (H : A → ℝ) (w : I → ℝ)

def sample (H : A → ℝ) (w : I → ℝ) (x : I → A) := ∑ i, w i * H (x i)

def expected := ∑ i, w i * (p i).mean H

def noise (i : I) (a : A) := w i * (H a - (p i).mean H)

private theorem noise_pair {i j : I} (h : i ≠ j) :
    (Law.array p).mean (fun x => noise p H w i (x i) * noise p H w j (x j)) = 0 := by
  let D (u k : I) (a : A) := if u = k then noise p H w u a else 1
  have he (u : I) (x : I → A) : (∏ k, D u k (x k)) = noise p H w u (x u) := by
    rw [Finset.prod_eq_single_of_mem u (Finset.mem_univ _)]
    · simp [D]
    · intro k _ hk
      simp [D,Ne.symm hk]
  let F (k : I) (a : A) := D i k a * D j k a
  have hh (x : I → A) : noise p H w i (x i) * noise p H w j (x j) = ∏ k, F k (x k) := by
    simp only [F,Finset.prod_mul_distrib,he]
  simp_rw [hh]
  rw [Law.array_factor]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [F,D,h.symm,noise]
  rw [Law.mean_const_mul,Law.mean_sub,Law.mean_const,sub_self,mul_zero]

theorem variance (hb : ∀ a, |H a| ≤ 1) :
    (Law.array p).mean (fun x => (sample H w x - expected p H w)^2) ≤
      4 * ∑ i, w i ^ 2 := by
  have he (x : I → A) :
      sample H w x - expected p H w = ∑ i, noise p H w i (x i) := by
    simp only [sample,expected,noise,mul_sub,Finset.sum_sub_distrib]
  simp only [he,sq,Finset.sum_mul_sum,Law.mean_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => noise_pair p H w hj.symm)]
  apply Law.mean_le
  intro x
  have hi := (p i).abs_mean_bound hb
  have hh := (abs_sub (H (x i)) ((p i).mean H)).trans (add_le_add (hb _) hi)
  have hs : (H (x i) - (p i).mean H)^2 ≤ 4 := by
    simpa only [sq_abs,show ((1:ℝ)+1)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hh 2
  simp only [noise,← sq,mul_pow]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem compare (hb : ∀ a, |H a| ≤ 1) (c : ℝ) :
    (Law.array p).mean (fun x => (sample H w x - c)^2) ≤
      8 * ∑ i, w i ^ 2 + 2 * (expected p H w - c)^2 := by
  let d := expected p H w
  refine ((Law.array p).mean_mono (g := fun x =>
    2 * (sample H w x - d)^2 + 2 * (d-c)^2) (fun x => by
      linarith only [sq_nonneg (sample H w x - 2*d + c)])).trans ?_
  rw [Law.mean_add,Law.mean_const_mul,Law.mean_const]
  unfold d
  linarith only [variance p H w hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw
end
