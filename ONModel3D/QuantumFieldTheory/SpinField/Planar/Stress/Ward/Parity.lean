module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Sum

/-! A Wick estimate with a parity constraint. If two copies of the nearest
magnetic leg pair across the sphere, an odd number of legs remains on each
side and at least one further edge must cross. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace Insertion.Wick

open Finset NonGaussian.Pairing

variable {ι : Type} [LinearOrder ι]

theorem pairSum_odd (C : ι → ι → ℝ) (s : Finset ι) (ho : s.card % 2 = 1) :
    pairSum C s = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp at ho
    have hi := s.min'_mem hs
    rw [pairSum_step _ hi s.min'_le]
    refine sum_eq_zero fun j hj => ?_
    have hpos := card_pos.mpr (show (s.erase (s.min' hs)).Nonempty from ⟨j,hj⟩)
    rw [ih _ (erase_pair_ssubset hi j) ?_, mul_zero]
    rw [card_erase_of_mem hj, card_erase_of_mem hi]
    rw [card_erase_of_mem hi] at hpos
    omega

namespace Parity

def flag (A : Finset ι) (i : ι) : ℤ := if i ∈ A then 1 else 0

def number (A s : Finset ι) : ℤ := ∑ i ∈ s, flag A i

theorem number_univ [Fintype ι] (A : Finset ι) : number A univ = A.card := by
  have he : univ.filter (· ∈ A) = A := by ext; simp
  simp only [number, flag, sum_boole, he]

theorem number_nonneg (A s : Finset ι) : 0 ≤ number A s :=
  sum_nonneg fun _ _ => by unfold flag; split <;> norm_num

theorem number_le [Fintype ι] (A s : Finset ι) : number A s ≤ A.card := by
  rw [← number_univ A]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => by
    unfold flag
    split <;> norm_num

theorem number_remove (A : Finset ι) {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s.erase i) :
    number A s = number A ((s.erase i).erase j) + flag A j + flag A i := by
  rw [number, number, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj]
  ring

/-- The exponent needed by a single contraction. Here `A` is one side of
the reflection and `Z` contains the distinguished pair of mirror images. -/
def edge (A Z : Finset ι) (i j : ι) : ℤ :=
  if flag A i = flag A j then 0 else flag Z i + flag Z j - 1

def residual (A Z s : Finset ι) : ℤ :=
  if number A s % 2 = 1 then number Z s - 1 else 0

theorem flag_bounds (A : Finset ι) (i : ι) : 0 ≤ flag A i ∧ flag A i ≤ 1 := by
  unfold flag
  split <;> norm_num

theorem residual_step [Fintype ι] (A Z : Finset ι) (hz : Z.card ≤ 2)
    {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) :
    edge A Z i j + residual A Z ((s.erase i).erase j) ≤ residual A Z s := by
  have h := number_remove A hi hj
  have h' := number_remove Z hi hj
  have h₀ := number_nonneg Z ((s.erase i).erase j)
  have h₂ := number_le Z s
  have ha := flag_bounds A i
  have hb := flag_bounds A j
  have hc := flag_bounds Z i
  have hd := flag_bounds Z j
  unfold edge residual
  split_ifs <;> omega

variable [Fintype ι]

theorem estimate (A Z : Finset ι) (hz : Z.card ≤ 2)
    {R : ℝ} (hR : 1 ≤ R) {C : ι → ι → ℝ} {w d : ι → ℝ}
    (hc : ∀ i j, 0 ≤ C i j) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i j, i < j → w i * w j * C i j ≤ R ^ edge A Z i j * (d i * d j))
    (s : Finset ι) :
    (∏ i ∈ s, w i) * pairSum C s ≤
      R ^ residual A Z s * ∏ i ∈ s, ((Fintype.card ι : ℝ) + 1) * d i := by
  let N : ℝ := (Fintype.card ι : ℝ) + 1
  have hn : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hd' (i : ι) : 0 ≤ N * d i := mul_nonneg (zero_le_one.trans hn) (hd i)
  have hr : 0 < R := zero_lt_one.trans_le hR
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [residual, number]
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    rw [pairSum_step _ hi s.min'_le, mul_sum,
      ← mul_prod_erase s (fun k => ((Fintype.card ι : ℝ)+1) * d k) hi]
    have hstep (j : ι) (hj : j ∈ s.erase i) :
        (∏ k ∈ s, w k) * (C i j * pairSum C ((s.erase i).erase j)) ≤
          R ^ residual A Z s * (d i * ∏ k ∈ s.erase i, N * d k) := by
      have hij : i < j := lt_of_le_of_ne (s.min'_le _ (mem_of_mem_erase hj))
        (mem_erase.mp hj).1.symm
      let t := (s.erase i).erase j
      have hdt : 0 ≤ ∏ k ∈ t, N * d k := prod_nonneg fun k _ => hd' k
      have hde : 0 ≤ d i * d j := mul_nonneg (hd i) (hd j)
      calc
        _ = (w i * w j * C i j) * ((∏ k ∈ t, w k) * pairSum C t) := by
          rw [← mul_prod_erase s w hi, ← mul_prod_erase _ w hj]; unfold t; ring
        _ ≤ R ^ edge A Z i j * (d i * d j) *
            (R ^ residual A Z t * ∏ k ∈ t, N * d k) :=
          mul_le_mul (he i j hij) (ih t (erase_pair_ssubset hi j))
            (mul_nonneg (prod_nonneg fun k _ => hw k) (pairSum_nonneg hc _))
            (mul_nonneg (by positivity) hde)
        _ = R ^ (edge A Z i j + residual A Z t) *
            (d i * d j * ∏ k ∈ t, N * d k) := by
          rw [zpow_add₀ hr.ne']; ring
        _ ≤ _ := by
          refine mul_le_mul (zpow_le_zpow_right₀ hR (residual_step A Z hz hi hj))
            ?_ (mul_nonneg hde hdt) (by positivity)
          rw [← mul_prod_erase (s.erase i) (fun k => N * d k) hj, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (hd j) hn) hdt) (hd i)
    refine (sum_le_sum hstep).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_left_comm, ← mul_assoc _ (d i)]
    have hcard : ((s.erase i).card : ℝ) ≤ N :=
      (Nat.cast_le.mpr (card_le_univ _)).trans (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (hd i)) (prod_nonneg fun k _ => hd' k))
      (by positivity)

theorem estimate_even (A Z : Finset ι) (hz : Z.card ≤ 2) (ha : A.card % 2 = 0)
    {R : ℝ} (hR : 1 ≤ R) {C : ι → ι → ℝ} {w d : ι → ℝ}
    (hc : ∀ i j, 0 ≤ C i j) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i j, i < j → w i * w j * C i j ≤ R ^ edge A Z i j * (d i * d j)) :
    (∏ i, w i) * pairSum C univ ≤ ∏ i, ((Fintype.card ι : ℝ) + 1) * d i := by
  have hu : residual A Z univ = 0 := by
    rw [residual, number_univ]
    split <;> omega
  simpa only [hu, zpow_zero, one_mul] using estimate A Z hz hR hc hw hd he univ

end Parity

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
