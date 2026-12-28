module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit

/-! # A Wick bound with summable rows and a fixed number of exterior legs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch

open Critical NonGaussian Threshold Filter MeasureTheory
open scoped Topology

open Pairing Finset

/-- Divide each vertex by its individual budget, and sum over possible
partners before passing to the next row of the Wick expansion. -/
theorem pairSum_le {ι : Type} [Fintype ι] [LinearOrder ι]
    {A : ι → ι → ℝ} {d : ι → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < d i)
    (h : ∀ i, (∑ j, if i = j then 0 else A i j / (d i * d j)) ≤ 1)
    (S : Finset ι) : pairSum A S ≤ ∏ i ∈ S, d i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    let i := S.min' hS
    have hi : i ∈ S := S.min'_mem hS
    have hr : (∑ j ∈ S.erase i, A i j / (d i * d j)) ≤ 1 := by
      refine le_trans ?_ (h i)
      let f := fun j => if i = j then (0:ℝ) else A i j / (d i * d j)
      have hn (j) : 0 ≤ f j := by
        unfold f
        split
        · exact le_rfl
        exact div_nonneg (hA _ _) (mul_pos (hd _) (hd _)).le
      refine (le_of_eq ?_).trans (sum_le_sum_of_subset_of_nonneg (f := f)
        (subset_univ (S.erase i)) (fun j _ _ => hn j))
      exact sum_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1.symm).symm
    rw [pairSum_step _ hi S.min'_le]
    refine le_trans ?_ (mul_le_of_le_one_left
      (prod_nonneg (fun j _ => (hd j).le) : 0 ≤ ∏ j ∈ S, d j) hr)
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    refine (mul_le_mul_of_nonneg_left (ih _ (erase_pair_ssubset hi j)) (hA i j)).trans_eq ?_
    rw [← mul_prod_erase S d hi, ← mul_prod_erase _ d hj,
      ← mul_assoc (d i), ← mul_assoc, div_mul_cancel₀ _ (mul_pos (hd _) (hd _)).ne']

/-- Weight used for every exterior leg. Its dependence on the number of
interior insertions is only linear. -/
def outside (d : ℝ) (n b : ℕ) : ℝ := 2 * ((n:ℝ) + b + 1) * (1 + d⁻¹)

variable {d : ℝ} {n b : ℕ}

private theorem outside_pos (hd : 0 < d) (n b : ℕ) : 0 < outside d n b := by
  unfold outside
  positivity

private theorem outside_mul (hd : 0 < d) (n b : ℕ) :
    2 * ((n:ℝ) + b + 1) ≤ outside d n b * d ∧
    2 * ((n:ℝ) + b + 1) ≤ outside d n b * outside d n b := by
  have h : 2 * ((n:ℝ) + b + 1) ≤ outside d n b :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  constructor
  · rw [outside, mul_assoc, add_mul, inv_mul_cancel₀ hd.ne', one_mul]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left hd.le)
  · have he : 1 ≤ outside d n b :=
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) b]) h
    exact h.trans (le_mul_of_one_le_right (outside_pos hd _ _).le he)

private theorem sparse {m : ℕ} {u : Fin m → ℝ} (hm : m ≤ n+b)
    (hu : ∀ i, u i ≤ 1 / (2 * ((n:ℝ)+b+1))) : ∑ i, u i ≤ 1/2 := by
  refine (sum_le_sum (fun i _ => hu i)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  have he : (m:ℝ) ≤ (n:ℝ)+b := by exact_mod_cast hm
  linarith

theorem contract {A : Fin (n+b) → Fin (n+b) → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, A i j ≤ 1)
    (hd : 0 < d) (hr : ∀ i : Fin n, (∑ j : Fin n,
      if i = j then 0 else A (i.castAdd b) (j.castAdd b)) ≤ d^2/2) :
    pairSum A univ ≤ d^n * outside d n b ^ b := by
  let w : Fin (n+b) → ℝ := Fin.append (fun _ : Fin n => d) (fun _ : Fin b => outside d n b)
  have hc (i : Fin n) : w (i.castAdd b) = d := by simp [w]
  have ho (i : Fin b) : w (i.natAdd n) = outside d n b := by simp [w]
  have hw (i : Fin (n+b)) : 0 < w i := by
    refine Fin.addCases (motive := fun i => 0 < w i) (fun j => ?_) (fun j => ?_) i
    · rw [hc]; exact hd
    · rw [ho]; exact outside_pos hd _ _
  let F := fun i j => if i = j then 0 else A i j / (w i * w j)
  have hu (i j) (h : 2 * ((n:ℝ)+b+1) ≤ w i * w j) :
      F i j ≤ 1 / (2 * ((n:ℝ)+b+1)) := by
    unfold F
    split
    · positivity
    exact div_le_div₀ zero_le_one (hb _ _) (by positivity) h
  have hv (i : Fin (n+b)) : 2 * ((n:ℝ)+b+1) ≤ outside d n b * w i := by
    refine Fin.addCases (motive := fun i => 2 * ((n:ℝ)+b+1) ≤ outside d n b * w i)
      (fun j => ?_) (fun j => ?_) i
    · rw [hc]; exact (outside_mul hd _ _).1
    · rw [ho]; exact (outside_mul hd _ _).2
  refine (pairSum_le hA hw ?_ univ).trans_eq (by
    simp [w, Fin.prod_univ_add])
  intro i
  change ∑ j, F i j ≤ 1
  refine Fin.addCases (motive := fun i => ∑ j, F i j ≤ 1) (fun k => ?_) (fun k => ?_) i
  · rw [Fin.sum_univ_add]
    have ht : (∑ j : Fin n, F (k.castAdd b) (j.castAdd b)) ≤ 1/2 := by
      have hs := div_le_div_of_nonneg_right (hr k) (sq_nonneg d)
      refine le_trans (le_of_eq ?_) (hs.trans_eq (by field_simp))
      rw [sum_div]
      apply sum_congr rfl
      intro j _
      simp only [F, hc, Fin.castAdd_inj, ite_div, zero_div, sq]
    have he : (∑ j : Fin b, F (k.castAdd b) (j.natAdd n)) ≤ 1/2 := by
      refine sparse (n := n) (b := b) (by omega) (fun j => hu _ _ ?_)
      rw [ho, mul_comm _ (outside d n b)]
      exact hv _
    exact (add_le_add ht he).trans_eq (by norm_num)
  · refine (sparse (n := n) (b := b) le_rfl (fun j => hu _ _ ?_)).trans (by norm_num)
    rw [ho]
    exact hv _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch
end
