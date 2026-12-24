module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Row
import Mathlib.Tactic.Positivity

/-! The sum of a nonnegative function over a slab of a cube. Every layer is
bounded by the average over the cube and the slopes, continuity/strip-tail.md
section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a : Site} {n : ℕ} {i : Fin 3} {f : Site → ℝ} {c w : ℝ}

/-- The sites of a cube within a given distance of a coordinate plane. -/
def slab (a : Site) (n : ℕ) (i : Fin 3) (c w : ℝ) : Finset Site :=
  (cube a n).filter fun x => |(x i : ℝ) - c| ≤ w

/-- One layer, repeated along the transverse direction. -/
theorem layer_le (hn : 0 < n) (f : Site → ℝ) {t : ℤ} (ht : t ∈ Finset.Ico (a i) (a i + n)) :
    ∑ x ∈ cube a n, f (Function.update x i t) ≤
      ∑ x ∈ cube a n, f x + n * ∑ e ∈ bondsIn (cube a n), slope f e := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : ∑ x ∈ cube a n, ∑ s ∈ Finset.Ico (a i) (a i + n), f (Function.update x i t) ≤
      ∑ x ∈ cube a n, ∑ s ∈ Finset.Ico (a i) (a i + n),
        (f (Function.update x i s) + row a n (slope f) i x) :=
    Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun s hs => by
      have := oscillation (update_mem hx ht) hs f
      rw [Function.update_idem, row_update] at this
      linarith [(abs_le.mp this).2]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Ico_card, nsmul_eq_mul] at h
  rw [sum_update, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hr := sum_row_le (a := a) (n := n) (slope_nonneg f) i
  have := (mul_le_mul_iff_right₀ hn').mp (h.trans_eq (mul_add _ _ _).symm)
  linarith

theorem layer_count (n : ℕ) (b : ℤ) (c : ℝ) (hw : 0 ≤ w) :
    (((Finset.Ico b (b+n)).filter fun t : ℤ => |(t:ℝ) - c| ≤ w).card : ℝ) ≤ 2*w+1 := by
  have hs : (Finset.Ico b (b+n)).filter (fun t : ℤ => |(t:ℝ) - c| ≤ w) ⊆
      Finset.Icc ⌈c-w⌉ ⌊c+w⌋ := by
    intro t ht
    have h := abs_le.mp (Finset.mem_filter.mp ht).2
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
  rw [Int.card_Icc]
  have h₁ := Int.floor_le (c+w)
  have h₂ := Int.le_ceil (c-w)
  rcases le_or_gt 0 (⌊c+w⌋+1-⌈c-w⌉) with h | h
  · have : (((⌊c+w⌋+1-⌈c-w⌉).toNat : ℕ) : ℝ) = ((⌊c+w⌋+1-⌈c-w⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h
    rw [this]
    push_cast
    linarith
  · rw [Int.toNat_of_nonpos h.le]
    push_cast
    linarith

theorem slab_le (hn : 0 < n) (hf : ∀ x, 0 ≤ f x) (hw : 0 ≤ w) (c : ℝ) :
    n * ∑ x ∈ slab a n i c w, f x ≤ (2*w+1) *
      (∑ x ∈ cube a n, f x + n * ∑ e ∈ bondsIn (cube a n), slope f e) := by
  let T := (Finset.Ico (a i) (a i + n)).filter fun t : ℤ => |(t:ℝ) - c| ≤ w
  have h := sum_update (a := a) (n := n) (fun x => if |(x i : ℝ) - c| ≤ w then f x else 0) i
  rw [← Finset.sum_filter, Finset.sum_comm] at h
  change _ = n * ∑ x ∈ slab a n i c w, f x at h
  rw [← h]
  have he : ∑ t ∈ Finset.Ico (a i) (a i + n), ∑ x ∈ cube a n,
      (if |((Function.update x i t) i : ℝ) - c| ≤ w then f (Function.update x i t) else 0) =
      ∑ t ∈ T, ∑ x ∈ cube a n, f (Function.update x i t) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Function.update_self]
    split <;> simp
  rw [he]
  have hG : 0 ≤ ∑ x ∈ cube a n, f x + n * ∑ e ∈ bondsIn (cube a n), slope f e :=
    add_nonneg (Finset.sum_nonneg fun x _ => hf x)
      (mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun e _ => slope_nonneg f e))
  refine (Finset.sum_le_card_nsmul T _ _ fun t ht =>
    layer_le hn f (Finset.mem_filter.mp ht).1).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (layer_count n (a i) c hw) hG

theorem slab_card (hn : 0 < n) (hw : 0 ≤ w) (c : ℝ) :
    ((slab a n i c w).card : ℝ) ≤ (2*w+1) * n^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := slab_le (a := a) (i := i) hn (f := fun _ => 1) (fun _ => zero_le_one) hw c
  have hz : ∑ e ∈ bondsIn (cube a n), slope (fun _ : Site => (1:ℝ)) e = 0 :=
    Finset.sum_eq_zero fun e _ => by simp [slope]
  rw [hz, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, cube_card_real, mul_one, mul_one] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) hn'
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
