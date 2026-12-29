module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity

/-! Time separation controls each forward row through the summable axial
power. Restricting the ordered word to any subset preserves that bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Wick

open Critical Collision NonGaussian.Pairing QFTInfra.Foundation Finset

variable {n : ℕ} {x : Config 2 n} {h Δ : ℝ}

private theorem pairSum_le_pow {ι : Type} [LinearOrder ι] {D : ι → ι → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hD : ∀ i j, 0 ≤ D i j)
    (hr : ∀ i (s : Finset ι), (∀ j ∈ s, i < j) → ∑ j ∈ s, D i j ≤ R ^ 2)
    (s : Finset ι) : pairSum D s ≤ R ^ s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hs
    · simp [he]
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    have hmin : ∀ j ∈ s, i ≤ j := s.min'_le
    rw [pairSum_step D hi hmin]
    rcases (s.erase i).eq_empty_or_nonempty with he | ⟨j,hj⟩
    · rw [he, sum_empty]
      exact pow_nonneg hR _
    have hc : 2 ≤ s.card := by
      have hpos := card_pos.mpr (show (s.erase i).Nonempty from ⟨j,hj⟩)
      rw [card_erase_of_mem hi] at hpos
      omega
    calc
      _ ≤ ∑ j ∈ s.erase i, D i j * R ^ (s.card - 2) := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hD i j)
        have he : ((s.erase i).erase j).card = s.card - 2 := by
          rw [card_erase_of_mem hj, card_erase_of_mem hi]
          omega
        rw [← he]
        exact ih _ (erase_pair_ssubset hi j)
      _ ≤ R ^ 2 * R ^ (s.card - 2) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hr i (s.erase i) fun j hj =>
          lt_of_le_of_ne (hmin j (mem_of_mem_erase hj)) (mem_erase.mp hj).1.symm)
          (pow_nonneg hR _)
      _ = R ^ s.card := by rw [← pow_add, show 2 + (s.card - 2) = s.card by omega]

private theorem gap_pos (hh : 0 < h) {i j : Fin n} (hij : i < j) :
    0 < ((j.val - i.val : ℕ) : ℝ) * h :=
  mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)) hh

/-- The ordered separation makes the points distinct in the full configuration. -/
theorem injective (hh : 0 < h)
    (hx : ∀ i j, i < j → ((j.val - i.val : ℕ) : ℝ) * h ≤ x j 0 - x i 0) :
    Function.Injective x := by
  have hn (i j : Fin n) (hij : i < j) : x i ≠ x j := by
    intro he
    have ht := (gap_pos hh hij).trans_le (hx i j hij)
    rw [he, sub_self] at ht
    exact (lt_irrefl 0) ht
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hn i j hij he).elim
  · exact hij
  · exact (hn j i hij he.symm).elim

private theorem forward (hd : 1/2 < Δ) (hh : 0 < h) {i j : Fin n} (hij : i < j)
    (hx : ((j.val - i.val : ℕ) : ℝ) * h ≤ x j 0 - x i 0) :
    powerKernel Δ (x i) (x j) ≤ ((j.val - i.val : ℕ) : ℝ) ^ (-(2*Δ)) * h ^ (-(2*Δ)) := by
  have hp := (gap_pos hh hij).trans_le hx
  have hr : x j 0 - x i 0 ≤ Critical.Interaction.radius (x i - x j) := by
    refine le_trans ?_ (norm_le_radius (x i - x j))
    have hn := norm_le_pi_norm (x i - x j) 0
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (sub_pos.mp hp).le), neg_sub]
      at hn
    exact hn
  unfold powerKernel
  rw [← Real.mul_rpow (Nat.cast_nonneg _) hh.le, neg_mul]
  exact Real.rpow_le_rpow_of_nonpos (gap_pos hh hij) (hx.trans hr) (by linarith)

/-- The number of allowed later partners enters only through a fixed positive
constant, independent of the length or choice of colors. -/
theorem power_bound (hd : 1/2 < Δ) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (h : ℝ),
      0 < h → (∀ i j, i < j → ((j.val - i.val : ℕ) : ℝ) * h ≤ x j 0 - x i 0) →
      pairSum (sameColor l (fun i j => powerKernel Δ (x i) (x j))) univ ≤
        (C * h ^ (-Δ)) ^ n := by
  let P (k : ℕ) := (k : ℝ) ^ (-(2*Δ))
  let A := ∑' k, P k
  have hP : ∀ k, 0 ≤ P k := fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs : Summable P := by
    simpa only [P, Real.rpow_neg (Nat.cast_nonneg _)] using
      Real.summable_nat_rpow_inv.mpr (show 1 < 2*Δ by linarith)
  have hA : 0 ≤ A := tsum_nonneg hP
  let C := Real.sqrt (1+A)
  have hC : 0 < C := Real.sqrt_pos.mpr (by linarith)
  refine ⟨C,hC,fun n l x h hh hx => ?_⟩
  let D := sameColor l (fun i j => powerKernel Δ (x i) (x j))
  have hD : ∀ i j, 0 ≤ D i j := by
    intro i j
    unfold D sameColor powerKernel
    split
    · exact Real.rpow_nonneg ((norm_nonneg _).trans (norm_le_radius _)) _
    · rfl
  have hR : 0 ≤ C * h ^ (-Δ) := mul_nonneg hC.le (Real.rpow_nonneg hh.le _)
  suffices hr : ∀ i (s : Finset (Fin n)), (∀ j ∈ s, i < j) →
      ∑ j ∈ s, D i j ≤ (C * h ^ (-Δ)) ^ 2 by
    simpa only [card_univ, Fintype.card_fin] using pairSum_le_pow hR hD hr univ
  intro i s hsi
  have hsum : (∑ j ∈ s, P (j.val - i.val)) ≤ A := by
    let k (j : Fin n) := j.val - i.val
    have hk : (↑s : Set (Fin n)).InjOn k := by
      intro j hj j' hj' he
      have h₁ : i.val < j.val := hsi j hj
      have h₂ : i.val < j'.val := hsi j' hj'
      exact Fin.ext (by dsimp only [k] at he; omega)
    calc
      _ = ∑ m ∈ s.image k, P m := (sum_image (fun _ hj _ hj' he => hk hj hj' he)).symm
      _ ≤ A := hs.sum_le_tsum _ (fun k _ => hP k)
  have hh' : 0 ≤ h ^ (-(2*Δ)) := Real.rpow_nonneg hh.le _
  calc
    _ ≤ ∑ j ∈ s, P (j.val-i.val) * h ^ (-(2*Δ)) := by
      refine sum_le_sum fun j hj => ?_
      unfold D sameColor
      split
      · exact forward hd hh (hsi j hj) (hx i j (hsi j hj))
      · exact mul_nonneg (hP _) hh'
    _ ≤ A * h ^ (-(2*Δ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hsum hh'
    _ ≤ (1+A) * h ^ (-(2*Δ)) := by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hh'
    _ = (C * h ^ (-Δ)) ^ 2 := by
      have he : (h ^ (-Δ)) ^ 2 = h ^ (-(2*Δ)) := by
        rw [pow_two, ← Real.rpow_add hh, show -Δ + -Δ = -(2*Δ) by ring]
      rw [mul_pow, show C ^ 2 = 1+A from Real.sq_sqrt (by linarith), he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Wick
