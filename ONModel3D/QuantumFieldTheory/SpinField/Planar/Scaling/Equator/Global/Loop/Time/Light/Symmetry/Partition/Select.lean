module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite weighted selection with one lower bound and finitely many error bounds. -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry.Partition

/-- A large weighted average and small average errors ensure that a positive-weight
point has a large value and all errors below the prescribed threshold. -/
theorem select_large {ι J : Type*} [Fintype ι] [Fintype J]
    (w d e : ι → ℝ) (f : J → ι → ℝ) {L δ ε c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hL : 0 ≤ L) (hd : ∀ i, d i ≤ L)
    (havg : 2 * δ ≤ ∑ i, w i * d i)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ j i, 0 ≤ f j i)
    (hce : ∑ i, w i * e i ≤ c) (hcf : ∀ j, ∑ i, w i * f j i ≤ c)
    (hsmall : (L + 1) * (1 + (Fintype.card J : ℝ)) * c < ε * δ) :
    ∃ i, 0 < w i ∧ δ ≤ d i ∧ e i ≤ ε ∧ ∀ j, f j i ≤ ε := by
  classical
  by_contra hnone
  let g (i : ι) := e i + ∑ j, f j i
  have hg (i : ι) : 0 ≤ g i := add_nonneg (he i) (Finset.sum_nonneg fun j _ => hf j i)
  let k := (L + 1) / ε
  have hk : 0 ≤ k := div_nonneg (by linarith) hε.le
  have hpoint (i : ι) : w i * d i ≤ w i * (δ + k * g i) := by
    rcases (hw i).eq_or_lt with hzero | hpos
    · simp [← hzero]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    by_cases hdi : δ ≤ d i
    · have hgi : ε ≤ g i := by
        by_contra! hlt
        apply hnone
        refine ⟨i, hpos, hdi, ?_, fun j => ?_⟩
        · exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hf j i)).trans hlt.le
        · have hsumf : f j i ≤ ∑ a, f a i :=
            Finset.single_le_sum (fun a _ => hf a i) (Finset.mem_univ j)
          exact (hsumf.trans (le_add_of_nonneg_left (he i))).trans hlt.le
      have hlarge : L + 1 ≤ k * g i := calc
        _ = k * ε := by dsimp [k]; rw [div_mul_cancel₀ _ hε.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hgi hk
      linarith [hd i]
    · linarith [mul_nonneg hk (hg i)]
  have htotal : ∑ i, w i * g i ≤ (1 + (Fintype.card J : ℝ)) * c := calc
    _ = (∑ i, w i * e i) + ∑ j, ∑ i, w i * f j i := by
      simp only [g, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => w i * f j i)]
    _ ≤ c + ∑ _ : J, c := add_le_add hce (Finset.sum_le_sum fun j _ => hcf j)
    _ = _ := by simp [add_mul]
  have hbudget : k * ((1 + (Fintype.card J : ℝ)) * c) < δ := by
    dsimp [k]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hε]
    simpa only [mul_assoc, mul_comm δ ε] using hsmall
  have hcontr : 2 * δ < 2 * δ := calc
    _ ≤ ∑ i, w i * d i := havg
    _ ≤ ∑ i, w i * (δ + k * g i) := Finset.sum_le_sum fun i _ => hpoint i
    _ = δ + k * (∑ i, w i * g i) := by
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (w _) k,
        ← Finset.sum_mul, hsum, one_mul, ← Finset.mul_sum]
    _ ≤ δ + k * ((1 + (Fintype.card J : ℝ)) * c) :=
      add_le_add (le_refl δ) (mul_le_mul_of_nonneg_left htotal hk)
    _ < 2 * δ := by linarith
  exact (lt_irrefl _ hcontr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry.Partition
