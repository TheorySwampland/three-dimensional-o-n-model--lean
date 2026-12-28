module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Slot
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! At fixed order, the normalized volume of the near diagonals is
cubic in their physical thickness. Both labels in a close pair may
refer to the same bond. The estimate is uniform in the lattice step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Forest (gap domain positions mass sum_positions volumeFactor volumeFactor_pos)
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {M n : ℕ} {δ : ℝ}

theorem volume_bound (I : Type) [Fintype I] [DecidableEq I] (M : ℕ) (hn : 0 < n) :
    ((positions I M n).card : ℝ) ≤ volumeFactor M ^ Fintype.card I *
      ((n : ℝ) ^ 3) ^ Fintype.card I := by
  rw [positions, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Nat.cast_pow, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Thermal.Dose.Forest.domain_card M hn) _

private theorem volume_lower (M n : ℕ) : (n : ℝ) ^ 3 ≤ (domain M n).card := by
  rw [domain, Finset.card_product, Finset.card_univ, Fintype.card_fin, Pressure.box_card]
  have h : n ≤ (M + 1) * n := Nat.le_mul_of_pos_left _ (by omega)
  exact_mod_cast (Nat.pow_le_pow_left (by omega : n ≤ 2 * ((M+1)*n) + 1) 3).trans
    (Nat.le_mul_of_pos_right _ (by decide : 0 < 3))

def near (δ : ℝ) (n : ℕ) (x : I → LatticeBond) : Prop :=
  ∃ i j, i ≠ j ∧ gap (x i) (x j) ≤ δ * n

private def close (δ : ℝ) (n : ℕ) (x : I → LatticeBond) (i j : I) : ℝ :=
  if i ≠ j ∧ gap (x i) (x j) ≤ δ * n then 1 else 0

private theorem pair_bound (M n : ℕ) (hδ : 0 ≤ δ) (i j : I) :
    (∑ x ∈ positions I M n, close δ n x i j) ≤
      ∑ _x ∈ positions I M n, 81 * δ ^ 3 := by
  by_cases hj : j = i
  · subst j
    simp only [close, ne_eq, not_true_eq_false, false_and, ite_false, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => by positivity
  let D := domain M n
  let H := {t : I // t ≠ i} → ↥D
  let F (w : ↥D × H) := if gap w.1.val (w.2 ⟨j,hj⟩).val ≤ δ * n then (1 : ℝ) else 0
  have hs : (∑ x ∈ positions I M n, close δ n x i j) = ∑ w, F w := by
    rw [sum_positions, ← (Equiv.funSplitAt i ↥D).sum_comp F]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact if_congr (and_iff_right (Ne.symm hj)) rfl rfl
  rw [hs, sum_positions, (Equiv.funSplitAt i ↥D).sum_comp (fun _ => 81 * δ ^ 3),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := ↥D))]
  refine Finset.sum_le_sum fun w _ => ?_
  simp only [F]
  rw [Finset.sum_coe_sort D (fun z => if gap z (w ⟨j,hj⟩).val ≤ δ * n then (1 : ℝ) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  refine (Thermal.Dose.Forest.ball_card D _ (by positivity : 0 ≤ δ * (n : ℝ))).trans ?_
  rw [mul_pow, ← mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (volume_lower M n) (by positivity)

private theorem near_le (δ : ℝ) (n : ℕ) (x : I → LatticeBond) :
    (if near δ n x then (1 : ℝ) else 0) ≤ ∑ i, ∑ j, close δ n x i j := by
  have hp (i j : I) : 0 ≤ close δ n x i j := ite_nonneg zero_le_one le_rfl
  by_cases h : near δ n x
  · rw [ite_eq_left h]
    obtain ⟨i,j,hij,hg⟩ := h
    refine le_trans ?_ (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun s _ => hp t s)
      (Finset.mem_univ i))
    exact (ite_eq_left (α := ℝ) (t := 1) (e := 0) (And.intro hij hg)).symm.le.trans
      (Finset.single_le_sum (fun s _ => hp i s) (Finset.mem_univ j))
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hp i j

def diagonalCost (I : Type) [Fintype I] (M : ℕ) : ℝ :=
  (Fintype.card I : ℝ) ^ 2 * 81 * volumeFactor M ^ Fintype.card I

theorem diagonal (I : Type) [Fintype I] [DecidableEq I] (M : ℕ) (hn : 0 < n) (hδ : 0 ≤ δ) :
    mass M n (fun x : I → LatticeBond => if near δ n x then 1 else 0) ≤
      diagonalCost I M * δ ^ 3 := by
  rw [mass, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun x _ => near_le δ n x).trans ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := positions I M n)]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair_bound M n hδ i j).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (volume_bound I M hn) (by positivity))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_
  unfold diagonalCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
