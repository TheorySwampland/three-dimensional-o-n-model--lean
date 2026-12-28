module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Series
import Mathlib.Tactic.Linarith

/-! The high-degree remainders of a finite composition, allowing
small exponential growth before inserting the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

open FormalMultilinearSeries

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {a : ι → ℝ} {y : ι → E} {p : ι → FormalMultilinearSeries ℝ E F}
    {q : ι → FormalMultilinearSeries ℝ F G}

/-- The loss is charged once to each *fixed* composition, so the
omitted triangle still has more than m powers of a. -/
theorem Controlled.compose (hp : Controlled l a p) (hq : Controlled l a q)
    (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s) (h₀ : ∀ s, p s 0 = 0)
    (m : ℕ) :
    (fun s => jet q m (jet p m y) s - jet (fun t => (q t).comp (p t)) m y s)
      =O[l] rate a (m+1/2) := by
  classical
  let U := compPartialSumTarget 0 (m+1) (m+1)
  let V : Finset (Σ n, Composition n) := (range (m+1)).sigma fun _ => univ
  have hVU : V ⊆ U := by
    intro i hi
    have hi' := mem_range.mp (mem_sigma.mp hi).1
    exact mem_compPartialSumTarget_iff.mpr
      ⟨Nat.zero_le _, i.2.length_le.trans_lt hi', fun j => (i.2.blocksFun_le j).trans_lt hi'⟩
  let A (i : Σ n, Composition n) (s : ι) :=
    (q s).compAlongComposition (p s) i.2 (fun _ => y s)
  have htail : (fun s => ∑ i ∈ U \ V, A i s) =O[l] rate a (m+1/2) := by
    apply IsBigO.fun_sum (A := A)
    intro i hi
    have hm : m + 1 ≤ i.1 := le_of_not_gt fun h =>
      (mem_sdiff.mp hi).2 (mem_sigma.mpr ⟨mem_range.mpr h, mem_univ _⟩)
    have hc : (m:ℝ) + 1 ≤ i.1 := by exact_mod_cast hm
    exact (diagonal (hp.along hq ha i.2) ha hy (by norm_num : (0:ℝ) < 1/2)).trans
      (rate_mono ha (by linarith only [hc]))
  apply htail.congr_left
  intro s
  rw [sum_sdiff_eq_sub hVU]
  have hp₀ : jet p m y s = ∑ i ∈ Ico 1 (m+1), p s i (fun _ => y s) := by
    rw [sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.zero_le _)), sum_range_one, h₀ s]
    simp only [_root_.zero_apply, sub_zero]
    rfl
  congr 1
  · change _ = (q s).partialSum (m+1) (jet p m y s)
    rw [hp₀, comp_partialSum]
  · unfold V
    rw [sum_sigma]
    simp only [jet_eq_sum, term, FormalMultilinearSeries.comp, sum_apply, A]

theorem Controlled.exterior (hp : Controlled l a p) (ha : PositiveScale l a)
    (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s) {k m : ℕ} (hm : k ≤ m) :
    (fun s => jet p m y s - jet p k y s) =O[l] rate a (k+1/2) := by
  have ht (i : ℕ) (hi : i ∈ Ico (k+1) (m+1)) : term p i y =O[l] rate a (k+1/2) := by
    have hc : (k:ℝ) + 1 ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    exact (diagonal (hp i) ha hy (by norm_num : (0:ℝ) < 1/2)).trans
      (rate_mono ha (by linarith only [hc]))
  refine (IsBigO.fun_sum (A := fun i => term p i y) ht).congr_left fun s => ?_
  exact sum_Ico_eq_sub (fun i => term p i y s) (Nat.succ_le_succ hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
