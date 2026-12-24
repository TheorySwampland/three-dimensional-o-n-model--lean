module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Pattern
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Average
import Mathlib.Tactic.Positivity

/-! Mean square differences of the alternating table. A step changes the
table only at a layer boundary or at a sign change of a square wave,
center/frequency.md, lines 33–62. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Fold (square alternating period)

variable {P : ℕ} {F : Site → ℝ}

/-- The density of the points at which one step changes the function. -/
def jump (F : Site → ℝ) (v x : Site) : ℝ := by
  classical
  exact if F (x + v) = F x then 0 else 1

theorem jump_nonneg (F : Site → ℝ) (v x : Site) : 0 ≤ jump F v x := by
  unfold jump
  split_ifs <;> norm_num

theorem Periodic.jump (hF : Periodic P F) (v : Site) : Periodic P (jump F v) := fun x z => by
  have h : x + (P : ℤ) • z + v = x + v + (P : ℤ) • z := add_right_comm _ _ _
  unfold Spectrum.jump
  rw [h,hF,hF]

theorem square_sub_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : (a - b)^2 ≤ 4 := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  nlinarith

theorem sub_sq_le_jump (hb : ∀ x, |F x| ≤ 1) (v x : Site) (h : ℕ) :
    (F (x + (h : ℤ) • v) - F x)^2 ≤ 4 * ∑ s ∈ Finset.range h, jump F v (x + (s : ℤ) • v) := by
  by_cases hs : ∀ s < h, F (x + ((s+1 : ℕ) : ℤ) • v) = F (x + (s : ℤ) • v)
  · have he (s : ℕ) (hsh : s ≤ h) : F (x + (s : ℤ) • v) = F x := by
      induction s with
      | zero => rw [Nat.cast_zero,zero_smul,add_zero]
      | succ s ih => rw [hs s (by omega),ih (by omega)]
    rw [he h le_rfl,sub_self,zero_pow two_ne_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => jump_nonneg _ _ _)
  · push Not at hs
    obtain ⟨s,hsh,hne⟩ := hs
    have h1 : jump F v (x + (s : ℤ) • v) = 1 := by
      unfold jump
      refine ite_eq_right fun h' => hne ?_
      rw [Nat.cast_succ,add_smul,one_smul,← add_assoc,h']
    have h2 := Finset.single_le_sum (f := fun s : ℕ => jump F v (x + (s : ℤ) • v))
      (fun s _ => jump_nonneg F v (x + (s : ℤ) • v)) (Finset.mem_range.mpr hsh)
    rw [h1] at h2
    linarith only [square_sub_le (hb (x + (h : ℤ) • v)) (hb x),h2]

theorem average_sub_sq_le (hP : 0 < P) (hF : Periodic P F) (hb : ∀ x, |F x| ≤ 1) (v : Site)
    (h : ℕ) : average P (fun x => (F (x + (h : ℤ) • v) - F x)^2) ≤
      4 * h * average P (jump F v) := by
  refine (average_mono fun x => sub_sq_le_jump hb v x h).trans_eq ?_
  rw [average_mul]
  have hs := average_sum (P := P) (Finset.range h) fun (s : ℕ) x => jump F v (x + (s : ℤ) • v)
  rw [hs,Finset.sum_congr rfl fun (s : ℕ) _ => average_shift hP (hF.jump v) ((s : ℤ) • v),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- The indicator of divisibility. -/
def hit (m : ℕ) (a : ℤ) : ℝ := if (m : ℤ) ∣ a then 1 else 0

theorem hit_nonneg (m : ℕ) (a : ℤ) : 0 ≤ hit m a := by
  unfold hit
  split_ifs <;> norm_num

theorem jump_le_hit {v x : Site} {m : ℕ} {a : ℤ} (h : ¬(m : ℤ) ∣ a → F (x + v) = F x) :
    jump F v x ≤ hit m a := by
  by_cases ha : (m : ℤ) ∣ a
  · rw [hit,ite_eq_left ha]
    unfold jump
    split_ifs <;> norm_num
  · rw [jump,ite_eq_left (h ha)]
    exact hit_nonneg m a

theorem jump_le_hits {v x : Site} {m n : ℕ} {a b : ℤ}
    (h : ¬(m : ℤ) ∣ a → ¬(n : ℤ) ∣ b → F (x + v) = F x) :
    jump F v x ≤ hit m a + hit n b := by
  by_cases ha : (m : ℤ) ∣ a
  · have h1 : hit m a = 1 := ite_eq_left ha
    have h2 : jump F v x ≤ 1 := by
      unfold jump
      split_ifs <;> norm_num
    linarith only [h1,h2,hit_nonneg n b]
  · have h1 := jump_le_hit (F := F) (h ha)
    linarith only [h1,hit_nonneg m a]

/-- A step which does not enter a new cell keeps the quotient. -/
theorem div_succ {K : ℕ} (hK : 0 < K) {n : ℤ} (h : ¬(K : ℤ) ∣ n + 1) :
    (n + 1) / (K : ℤ) = n / K := by
  have hp : (0 : ℤ) < K := by exact_mod_cast hK
  have h1 := Int.emod_add_mul_ediv n K
  have h2 := Int.emod_nonneg n hp.ne'
  have h3 := Int.emod_lt_of_pos n hp
  have h4 : n % K + 1 < K := by
    rcases (Int.add_one_le_iff.mpr h3).eq_or_lt with h' | h'
    · refine (h ⟨n / K + 1,?_⟩).elim
      linear_combination h' - h1
    · exact h'
  rw [Int.ediv_eq_iff_of_pos hp]
  constructor <;> nlinarith

theorem square_succ {L : ℕ} (hL : 0 < L) {w : ℤ} (h : ¬(L : ℤ) ∣ w + 1) :
    square L (w + 1) = square L w := by
  unfold square
  rw [div_succ hL h]

theorem square_half {L : ℕ} (hL : 0 < L) (w : ℤ) : square L (w - L) = -square L w := by
  have h : (w - L) / (L : ℤ) = w / L - 1 := by
    have h' := Int.add_mul_ediv_right w (-1) (show (L : ℤ) ≠ 0 by exact_mod_cast hL.ne')
    rw [neg_one_mul,← sub_eq_add_neg] at h'
    exact h'
  have he : Even (w / (L : ℤ) - 1) ↔ ¬Even (w / (L : ℤ)) := Int.even_sub_one
  simp only [square,h,he]
  by_cases hw : Even (w / (L : ℤ)) <;> simp [hw]

section Table

variable {L L' K : ℕ}

/-- The part of the table on the bonds of direction `k`. -/
def part (L L' K : ℕ) (k : Fin 3) (x : Site) : ℝ := alternating L L' K (x,k)

theorem abs_part_le (k : Fin 3) (x : Site) : |part L L' K k x| ≤ 1 :=
  Fold.abs_alternating_le L L' K (x,k)

theorem part_periodic (hK : 0 < K) (hP : period L L' K ∣ P) (k : Fin 3) :
    Periodic P (part L L' K k) := by
  obtain ⟨c,rfl⟩ := hP
  intro x z
  have h : ((period L L' K * c : ℕ) : ℤ) • z = (period L L' K : ℤ) • ((c : ℤ) • z) := by
    rw [smul_smul,Nat.cast_mul]
  unfold part
  rw [h]
  exact Fold.alternating_period hK L L' x _ k

/-- The index of the layer of a site. -/
def layerIndex (K : ℕ) (x : Site) : ℤ := (x 0 + x 1) / K

theorem part_zero (x : Site) : part L L' K 0 x = if Even (layerIndex K x) then
    square L (x 1 - layerIndex K x / 2 * K) * square L' (x 2) else 0 := by
  by_cases h : Even (layerIndex K x) <;>
    simp only [h] <;> unfold layerIndex at h ⊢ <;> simp [part,alternating,h]

theorem part_one (x : Site) : part L L' K 1 x = if Even (layerIndex K x) then 0 else
    square L ((layerIndex K x / 2 + 1) * K - x 0) * square L' (x 2) := by
  by_cases h : Even (layerIndex K x) <;>
    simp only [h] <;> unfold layerIndex at h ⊢ <;> simp [part,alternating,h]

theorem part_sq (x : Site) : part L L' K 0 x^2 + part L L' K 1 x^2 = 1 := by
  rw [part_zero,part_one]
  have h1 := Fold.square_mul_self L (x 1 - layerIndex K x / 2 * K)
  have h2 := Fold.square_mul_self L ((layerIndex K x / 2 + 1) * K - x 0)
  have h3 := Fold.square_mul_self L' (x 2)
  split_ifs
  · linear_combination square L' (x 2)^2 * h1 + h3
  · linear_combination square L' (x 2)^2 * h2 + h3

/-- The density of points whose shifted linear reading is divisible. -/
theorem average_hit (hP : 0 < P) {m : ℕ} (hm : 0 < m) {a : Site → ℤ}
    (ha : Periodic P fun x => hit m (a x)) (v : Site) {e : ℤ} (he : e = 1 ∨ e = -1)
    (hv : ∀ x (s : ℕ), a (x + (s : ℤ) • v) = a x + e * s) :
    average P (fun x => hit m (a x)) ≤ 1 / m := by
  refine average_orbit hP ha v hm fun x => ?_
  simp only [hv]
  rcases he with rfl | rfl
  · simp only [one_mul]
    exact (sum_dvd m hm (a x)).le
  · refine le_of_eq (Eq.trans ?_ (sum_dvd m hm (-a x)))
    refine Finset.sum_congr rfl fun s _ => ?_
    have h : a x + -1 * (s : ℤ) = -(-a x + s) := by ring
    rw [hit]
    exact if_congr (by rw [h,Int.dvd_neg]) rfl rfl

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
