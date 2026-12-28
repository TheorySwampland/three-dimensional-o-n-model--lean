module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile

/-! A grid of smaller translated cubes fits inside the large
window, including its boundary. The remote sites occupy at least
half of that window for every marked site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open StatisticalMechanics.PhaseDiagram
open Jump (tile mem_tile tile_card)

namespace Grid

private theorem axis {R : ℤ} (hR : 0 ≤ R) {k : ℕ} (hk : 1 ≤ k)
    {x : ℤ} (hx : |x| ≤ (k:ℤ)*R) :
    ∃ j : ℤ, |x - R*j| ≤ R ∧ |R*j| + R ≤ (k:ℤ)*R := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hx ⊢
    have hp : 0 ≤ (k:ℤ)*R := by positivity
    by_cases hk' : k = 0
    · subst k
      refine ⟨0, ?_⟩
      simpa using hx
    by_cases h : |x| ≤ (k:ℤ)*R
    · obtain ⟨j,hj,hh⟩ := ih (by omega) h
      exact ⟨j,hj,hh.trans (le_add_of_nonneg_right hR)⟩
    rw [abs_le] at hx h
    by_cases hpos : 0 ≤ x
    · refine ⟨k,?_⟩
      rw [mul_comm R, abs_le, abs_of_nonneg hp]
      omega
    refine ⟨-(k:ℤ),?_⟩
    rw [mul_neg, mul_comm R, abs_le, abs_neg, abs_of_nonneg hp]
    omega

def center (r : ℕ) (z j : Site) : Site :=
  fun a => z a + ((3*r:ℕ):ℤ) * j a

theorem locate {t r : ℕ} (ht : 1 ≤ t) (hd : r ∣ t) {i z : Site} (hi : i ∈ tile t z) :
    ∃ j : Site, i ∈ tile r (center r z j) ∧ tile r (center r z j) ⊆ tile t z := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 1 ≤ k := by
    by_contra! hn
    simp [show k = 0 by omega] at ht
  have he : ((3*(r*k):ℕ):ℤ) = k * ((3*r:ℕ):ℤ) := by push_cast; ring
  rw [mem_tile, Pressure.box_mem_iff] at hi
  have hm (a) := axis (show 0 ≤ ((3*r:ℕ):ℤ) by positivity) hk
    (show |i a - z a| ≤ (k:ℤ) * ((3*r:ℕ):ℤ) by rw [← he,abs_le]; exact hi a)
  choose j hj hh using hm
  refine ⟨j, mem_tile.mpr ((Pressure.box_mem_iff ..).mpr fun a => ?_), ?_⟩
  · simp only [Pi.sub_apply, center, ← sub_sub]
    exact abs_le.mp (hj a)
  intro v hv
  rw [mem_tile, Pressure.box_mem_iff] at hv ⊢
  intro a
  have hm := hv a
  have hl := abs_le.mp (le_sub_iff_add_le.mpr (hh a))
  rw [he]
  simp only [Pi.sub_apply, center] at hm ⊢
  omega

def remote (t : ℕ) (z i : Site) : Finset Site :=
  (tile t z).filter fun w => w-i ∉ box t

theorem half {t : ℕ} (ht : 1 ≤ t) (z i : Site) :
    (tile t z).card ≤ 2 * (remote t z i).card := by
  have hu : ((tile t z).filter fun w => w-i ∈ box t).card ≤ (box t).card := by
    refine Finset.card_le_card_of_injOn (fun w => w-i)
      (fun _ h => (Finset.mem_filter.mp h).2) fun _ _ _ _ h => sub_left_injective h
  have he : 2*(box t).card ≤ (tile t z).card := by
    rw [tile_card, Pressure.box_card, Pressure.box_card]
    have hl := Nat.pow_le_pow_left (by omega : 2*(2*t+1) ≤ 2*(3*t)+1) 3
    rw [mul_pow] at hl
    omega
  unfold remote
  have h := Finset.card_filter_add_card_filter_not (s := tile t z) (fun w => w-i ∈ box t)
  omega

theorem scale {t r M : ℕ} (ht : 1 ≤ t) (hu : t ≤ M*r) (z j : Site) :
    (tile t z).card ≤ M^3 * (tile r j).card := by
  have hm : 1 ≤ M := by
    by_contra! hn
    simp [show M = 0 by omega] at hu
    omega
  rw [tile_card, tile_card, Pressure.box_card, Pressure.box_card, ← mul_pow]
  apply Nat.pow_le_pow_left
  rw [mul_add, mul_one, mul_left_comm M 2, mul_left_comm M 3]
  omega

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
