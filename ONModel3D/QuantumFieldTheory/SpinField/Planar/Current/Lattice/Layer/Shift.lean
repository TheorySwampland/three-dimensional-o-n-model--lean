module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Face

/-!
# Averaging the avoiding words over independent shifts

A word from one side of a plane to the other visits every level between its
ends. Suppose that each of N layers has a list of shifts, one of which hits a
given word inside a large box. Then the sum over all choices of the masses of
avoiding words loses one shift in every layer, up to the words that leave the
box. These are paid by the six outer faces.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response ordinary ordinary_total)
open NonGaussian.Bridge.Prediction
open NonGaussian.Threshold (betaChi_pos)
open scoped ENNReal

variable {Λ : Finset Site} {a b : ↥Λ} {w : List ↥Λ}

local notation "g" => freeGraph betaChi_pos.le Λ

/-- A word crosses each level between its ends. -/
theorem word_level (hw : ordinary g 1 a b w ≠ 0) {l : ℤ} (ha : l < a.val 0) (hb : b.val 0 ≤ l) :
    ∃ x ∈ w, x.val 0 = l := by
  have hf := NonGaussian.Bridge.ordinary_first (hit := fun z : ↥Λ => z.val 0 ≤ l) g 1 hw hb
  obtain ⟨u, i, v, rfl, hi, hu, _⟩ := hf.split
  have hne : a ≠ i := by
    rintro rfl
    exact hi.not_gt ha
  obtain ⟨y, hy, hj⟩ := NonGaussian.Bridge.ordinary_last_step hne hw
  obtain ⟨c, hc⟩ := NonGaussian.Bridge.freeGraph_jump betaChi_pos.le Λ hj
  refine ⟨i, by simp, ?_⟩
  have h₁ : ¬ y.val 0 ≤ l := hu y hy
  have h₂ : (0 : ℤ) ≤ (Pi.single c 1 : Site) 0 ∧ (Pi.single c 1 : Site) 0 ≤ 1 := by
    rw [Pi.single_apply]
    split <;> norm_num
  rcases hc with hc | hc <;>
  · have h₃ := congrFun hc 0
    rw [Pi.add_apply] at h₃
    omega

/-- The mass of the words that avoid the observed set. -/
theorem misses_words (S : Finset ↥Λ) (a b : ↥Λ) :
    misses g S a b = ∑' w, if ∀ x ∈ w, x ∉ S then ordinary g 1 a b w else 0 := by
  rw [← ENNReal.add_right_inj (finite g S a b).1, through_add,
    ← ordinary_total g zero_le_one, through, ← tsum_add]
  refine tsum_congr fun w => ?_
  rw [visits]
  split <;> simp

variable {N : ℕ} {T : Type} [Fintype T] [DecidableEq T]

/-- The choices which never take the marked shift. -/
theorem card_avoid (c : Fin N → T) :
    (univ.filter fun s : Fin N → T => ∀ j, s j ≠ c j).card = (Fintype.card T - 1) ^ N := by
  have h : (univ.filter fun s : Fin N → T => ∀ j, s j ≠ c j) =
      Fintype.piFinset fun j => univ.erase (c j) := by
    ext s
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset]
  simp [card_erase_of_mem]

/-- Sum over all choices of the shifts. -/
theorem shift_sum (A : (Fin N → T) → Finset Site) {R : ℕ} (ha : a.val ∈ box R)
    (hit : ∀ w, ordinary g 1 a b w ≠ 0 → (∀ x ∈ w, x.val ∈ box R) →
      ∃ c : Fin N → T, ∀ s, (∃ j, s j = c j) → ∃ x ∈ w, x.val ∈ A s) :
    (∑ s, misses g (observedSites Λ (A s)) a b) ≤
      ((Fintype.card T - 1) ^ N : ℕ) * ENNReal.ofReal (response g 1 a b) +
        (Fintype.card T ^ N : ℕ) * ∑ e : Side, through g (observedSites Λ (face 0 R e)) a b := by
  simp only [misses_words]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ordinary_total g zero_le_one]
  simp only [through]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun w => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases h₀ : ordinary g 1 a b w = 0
  · rw [h₀, mul_zero]
    exact zero_le
  by_cases hb : ∀ x ∈ w, x.val ∈ box R
  · refine le_add_right (mul_le_mul_left ?_ _)
    obtain ⟨c, hc⟩ := hit w h₀ hb
    rw [← card_avoid c]
    refine Nat.cast_le.mpr (card_le_card fun s hs => mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩)
    obtain ⟨x, hx, hA⟩ := hc s ⟨j, hj⟩
    exact (mem_filter.mp hs).2 x hx ((mem_observedSites _ _ _).mpr hA)
  · refine le_add_left (mul_le_mul' (Nat.cast_le.mpr ?_) ?_)
    · refine (card_le_univ _).trans_eq ?_
      rw [Fintype.card_fun, Fintype.card_fin]
    · obtain ⟨e, x, hx, he⟩ := escape (o := 0) (R := R) (a := a) (by rwa [sub_zero]) h₀
        (by simpa only [sub_zero] using hb)
      refine le_trans ?_ (single_le_sum (f := fun e : Side =>
        visits g (observedSites Λ (face 0 R e)) a b w) (fun _ _ => zero_le) (mem_univ e))
      rw [visits, ite_eq_right (show ¬∀ i ∈ w, i ∉ observedSites Λ (face 0 R e) from
        fun hn => hn x hx ((mem_observedSites _ _ _).mpr he))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
