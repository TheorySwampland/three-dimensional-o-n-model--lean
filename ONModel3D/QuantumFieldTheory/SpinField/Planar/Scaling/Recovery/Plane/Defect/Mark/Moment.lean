module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Moment.Kernel
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! Each positive power of the panel Gram matrix is a sum over
one marked interval per copy. Matrix multiplication preserves their order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Matrix Balance.Heat.Board
open Scaling.Equator.Loop.Time.Lower
open scoped Kronecker

private theorem ordered_power {S X : Type} [Fintype S] [Fintype X] [DecidableEq X]
    (c : S → ℝ) (B : S → Matrix X X ℝ) (a : ℕ) :
    (∑ z, c z • B z) ^ a =
      ∑ z : Fin a → S, (∏ i, c (z i)) • (List.ofFn (fun i => B (z i))).prod := by
  induction a with
  | zero =>
    simp only [pow_zero, Fintype.prod_empty, List.ofFn_zero, List.prod_nil, one_smul,
      Fintype.sum_unique]
  | succ a ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv (fun _ : Fin (a + 1) => S)).sum_comp,
      Fintype.sum_prod_type, Matrix.sum_mul]
    simp only [Matrix.mul_sum, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, List.ofFn_succ, List.prod_cons,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg (· • _) (mul_comm _ _)

variable {I J K P : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [Fintype P]

private theorem cycle_sum (A : I × K → Matrix J J ℝ) (hA : ∀ p, (A p).IsHermitian)
    (L k : ℕ) (e : P ≃ (Fin L → I)) (w : Matrix P P ℝ) :
    let T := Balance.reflected A
    let Z := ∑ i, ∑ j, w i j • Time.channel (Time.slab A L) (e i) (e j)
    Z * T ^ (2 * k + 1) * Zᵀ * T ^ (2 * k + 1) =
      ∑ z : Index P, ((w ⊗ₖ w) z.1 z.2) •
        Time.interval (Time.flag A) (2 * L + 2 * (2 * k + 1)) (word L k e z) := by
  let G := (Balance.reflected A) ^ (2 * k + 1)
  let C (i j : P) := Time.channel (Time.slab A L) (e i) (e j)
  let Z := ∑ i, ∑ j, w i j • C i j
  let W := G * (Zᵀ * G)
  change Z * G * Zᵀ * G = _
  calc
    _ = Z * W := by simp only [W, Matrix.mul_assoc]
    _ = ∑ i, ∑ p, w i p • (C i p * W) := by
      simp only [Z, Matrix.sum_mul, Matrix.smul_mul]
    _ = ∑ i, ∑ p, ∑ j, ∑ q, (w i p * w j q) • (C i p * G * (C j q)ᵀ * G) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      simp only [W, Z, transpose_sum, transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul, Matrix.mul_assoc]
    _ = ∑ i, ∑ j, ∑ p, ∑ q, (w i p * w j q) • (C i p * G * (C j q)ᵀ * G) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, kroneckerMap_apply, ← word_interval A hA L k e, C, G]

theorem moment (A : I × K → Matrix J J ℝ) (H : Matrix (J × J) (J × J) ℝ)
    (hH : Balance.reflected A = Hᵀ * H) (hA : ∀ p, (A p).IsHermitian)
    (L k : ℕ) (e : P ≃ (Fin L → I)) (w : Matrix P P ℝ) (a : ℕ+) :
    let V := Duality.panel A H L k e w
    ((V * Vᵀ) ^ a.val).trace =
      ∑ z : Fin a.val → Index P, (∏ i, (w ⊗ₖ w) (z i).1 (z i).2) *
        (List.ofFn (fun i =>
          Time.interval (Time.flag A) (2 * L + 2 * (2 * k + 1)) (word L k e (z i)))).prod.trace := by
  dsimp only
  rw [panel_cycle A H hH L k e w a, cycle_sum A hA L k e w, ordered_power, trace_sum]
  simp only [trace_smul, smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
