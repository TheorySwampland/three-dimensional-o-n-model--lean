module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Joint

/-! Reassemble all source degrees in a fixed total degree without losing factorials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open Finset

def atDegree (eq : l+m = n) (P : V [×l]→L[ℝ] G) : (ℝ × V) [×n]→L[ℝ] G :=
  eq ▸ joint P m

theorem atDegree_bound (eq : l+m = n) (P : V [×l]→L[ℝ] G) :
    ‖atDegree eq P‖ ≤ ‖P‖ := by
  subst n
  exact joint_bound _ _

theorem atDegree_eval (eq : l+m = n) (P : V [×l]→L[ℝ] G) (t : ℝ) (v : V) :
    atDegree eq P (fun _ => (t,v)) = t^m • P (fun _ => v) := by
  subst n
  exact joint_eval ..

def collect (P : ℕ → FormalMultilinearSeries ℝ V G) : FormalMultilinearSeries ℝ (ℝ × V) G :=
  fun n => ∑ l ∈ range (n+1), if h : l ≤ n then atDegree (Nat.add_sub_of_le h) (P n l) else 0

theorem collect_eval (P : ℕ → FormalMultilinearSeries ℝ V G) (n : ℕ) (t : ℝ) (v : V) :
    collect P n (fun _ => (t,v)) =
      ∑ l ∈ range (n+1), t^(n-l) • P n l (fun _ => v) := by
  rw [collect,_root_.sum_apply]
  refine sum_congr rfl fun l hl => ?_
  rw [dite_eq_left (Nat.le_of_lt_succ (mem_range.mp hl)),atDegree_eval]

theorem collect_axis (P : ℕ → FormalMultilinearSeries ℝ V G) (n : ℕ) (v : V) :
    collect P n (fun _ => (0,v)) = P n n (fun _ => v) := by
  rw [collect_eval,sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n)),
    Nat.sub_self,pow_zero,one_smul]
  intro l hl h
  rw [zero_pow (by have := mem_range.mp hl; omega : n-l ≠ 0),zero_smul]

theorem geometric_count (n : ℕ) : ((n+1:ℕ):ℝ) ≤ 2^n := by
  exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)

omit [NormedSpace ℝ G] in
theorem count_bound {A : ℝ} (hA : 0 ≤ A) {m n : ℕ} (hm : m ≤ n)
    (P : ℕ → G) (h : ∀ i ≤ m, ‖P i‖ ≤ A^n) :
    ‖∑ i ∈ range (m+1), P i‖ ≤ (2*A)^n := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i hi =>
    h i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_)
  rw [card_range,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.succ_le_succ hm)).trans
    (geometric_count _)) (pow_nonneg hA _)

theorem collect_bound {A : ℝ} (hA : 0 ≤ A) {P : ℕ → FormalMultilinearSeries ℝ V G}
    (h : ∀ l ≤ n, ‖P n l‖ ≤ A^n) : ‖collect P n‖ ≤ (2*A)^n := by
  refine count_bound hA le_rfl _ fun l hl => ?_
  rw [dite_eq_left hl]
  exact (atDegree_bound _ _).trans (h l hl)

theorem collect_zero {P : ℕ → FormalMultilinearSeries ℝ V G}
    (h : ∀ l ≤ n, P n l = 0) : collect P n = 0 := by
  refine sum_eq_zero fun l hl => ?_
  have hn := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [dite_eq_left hn,h _ hn]
  apply norm_le_zero_iff.mp
  exact (atDegree_bound _ _).trans_eq norm_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
