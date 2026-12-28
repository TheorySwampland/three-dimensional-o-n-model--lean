module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Factor
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite Cauchy products for moving formal series. The coefficient is
an actual continuous multilinear map, also when either degree is zero.
No convergence radius is required for the moving arrays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet
open ContinuousMultilinearMap

variable {ι E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {l : Filter ι}

abbrev Family (ι E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ι → FormalMultilinearSeries ℝ E F

def block (B : F →L[ℝ] G →L[ℝ] H) {n i j : ℕ} (h : i+j = n)
    (p : E [×i]→L[ℝ] F) (q : E [×j]→L[ℝ] G) : E [×n]→L[ℝ] H :=
  let L := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin j => E) G H).flip q
  let M := (L.comp B).compContinuousMultilinearMap p
  domDomCongrₗᵢ ℝ E H (finSumFinEquiv.trans (finCongr h))
    ((currySumEquiv ℝ (Fin i) (Fin j) E H).symm M)

theorem block_diag (B : F →L[ℝ] G →L[ℝ] H) {n i j : ℕ} (h : i+j = n)
    (p : E [×i]→L[ℝ] F) (q : E [×j]→L[ℝ] G) (x : E) :
    block B h p q (fun _ => x) = B (p fun _ => x) (q fun _ => x) := rfl

theorem block_bound (B : F →L[ℝ] G →L[ℝ] H) {n i j : ℕ} (h : i+j = n)
    (p : E [×i]→L[ℝ] F) (q : E [×j]→L[ℝ] G) :
    ‖block B h p q‖ ≤ ‖B‖ * ‖p‖ * ‖q‖ := by
  let L := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin j => E) G H).flip q
  have hL : ‖L‖ ≤ ‖q‖ := by
    refine L.opNorm_le_bound (norm_nonneg _) fun g => ?_
    exact (g.norm_compContinuousMultilinearMap_le q).trans_eq (mul_comm _ _)
  rw [block, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hb := (L.opNorm_comp_le B).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  refine ((L.comp B).norm_compContinuousMultilinearMap_le p).trans ?_
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)

def product (B : F →L[ℝ] G →L[ℝ] H) (p : Family ι E F) (q : Family ι E G) : Family ι E H :=
  fun t n => ∑ i ∈ range (n+1), if hi : i ≤ n then
    block B (Nat.add_sub_of_le hi) (p t i) (q t (n-i)) else 0

theorem diag (B : F →L[ℝ] G →L[ℝ] H) (p : Family ι E F) (q : Family ι E G)
    (t : ι) (n : ℕ) (x : E) :
    product B p q t n (fun _ => x) =
      ∑ i ∈ range (n+1), B (p t i fun _ => x) (q t (n-i) fun _ => x) := by
  rw [product, sum_apply]
  refine sum_congr rfl fun i hi => ?_
  rw [dite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)), block_diag]

theorem bounded (B : F →L[ℝ] G →L[ℝ] H) {p : Family ι E F} {q : Family ι E G}
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) : BoundedCoeff l (product B p q) := by
  intro n
  unfold product
  refine IsBigO.fun_sum (A := fun i t => if hi : i ≤ n then
    block B (Nat.add_sub_of_le hi) (p t i) (q t (n-i)) else 0) ?_
  intro i hi
  have he := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [dite_eq_left he]
  refine (IsBigO.of_norm_le (fun t => block_bound B (Nat.add_sub_of_le he)
    (p t i) (q t (n-i)))).trans ?_
  simpa only [one_mul] using (((hp i).norm_left.const_mul_left ‖B‖).mul (hq (n-i)).norm_left)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
end
