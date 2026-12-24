module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Phase

/-! The unit table of a long box varies little under short transverse
translations. The change is of the order of the lateral surface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open FixedCenter.Large.Spectrum (energy energy_map move_apply variation)

/-- The translate which reads the function at `x + y`. -/
abbrev shift (y : Site) (f : Site →₀ ℝ) : Site →₀ ℝ := FixedCenter.Large.Spectrum.move y f

/-- The energy of a difference in terms of the overlap. -/
theorem energy_difference (f g : Site →₀ ℝ) {s : Finset Site} (hg : g.support ⊆ s) :
    energy (f - g) = energy f + energy g - 2 * ∑ x ∈ s, f x * g x := by
  classical
  let U := f.support ∪ s
  have h (a : Site →₀ ℝ) (ha : a.support ⊆ U) : energy a = ∑ x ∈ U, a x ^ 2 :=
    Finsupp.sum_of_support_subset _ ha _ fun _ _ => zero_pow two_ne_zero
  have hf : f.support ⊆ U := Finset.subset_union_left
  have hg' : g.support ⊆ U := hg.trans Finset.subset_union_right
  have hp : ∑ x ∈ s, f x * g x = ∑ x ∈ U, f x * g x := by
    refine Finset.sum_subset Finset.subset_union_right fun x _ hx => ?_
    rw [Finsupp.notMem_support_iff.mp fun h' => hx (hg h'), mul_zero]
  rw [h _ (Finsupp.support_sub.trans (Finset.union_subset hf hg')), h f hf, h g hg', hp,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sub_apply]
  ring

/-- The change under a translation in one of the short directions. -/
theorem energy_move_boxTable (T l k : ℕ) {i : Fin 3} (hi : i = 1 ∨ i = 2) :
    energy (shift (Pi.single i (k:ℤ)) (boxTable T l) - boxTable T l) ≤ 2 * k * (T * l) := by
  have hs : (boxTable T l).support ⊆ box (lengths T l) := support_extend _ _
  have he : energy (shift (Pi.single i (k:ℤ)) (boxTable T l)) = energy (boxTable T l) :=
    energy_map sub_left_injective _
  rw [energy_difference _ _ hs, he, energy_boxTable]
  let n : Fin 3 → ℕ := Function.update (lengths T l) i (l - k)
  have hli : lengths T l i = l := by rcases hi with rfl | rfl <;> rfl
  have hsub : box n ⊆ box (lengths T l) := fun x hx => mem_box.mpr fun j => by
    have h1 := mem_box.mp hx j
    by_cases hj : j = i
    · subst j
      rw [show n i = l - k from Function.update_self _ _ _] at h1
      rw [hli]
      omega
    · rwa [show n j = lengths T l j from Function.update_of_ne hj _ _] at h1
  have hc : ((box n).card : ℝ) ≤ ∑ x ∈ box (lengths T l),
      shift (Pi.single i (k:ℤ)) (boxTable T l) x * boxTable T l x := by
    have hx (x : Site) (h : x ∈ box (lengths T l)) :
        shift (Pi.single i (k:ℤ)) (boxTable T l) x * boxTable T l x =
          if x + Pi.single i (k:ℤ) ∈ box (lengths T l) then 1 else 0 := by
      rw [move_apply, boxTable, extend_apply, extend_apply, ite_eq_left h, mul_one]
    rw [Finset.sum_congr rfl hx, ← nsmul_one, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by split_ifs <;> norm_num)
    rw [ite_eq_left (mem_box.mpr fun j => ?_)]
    have h1 := mem_box.mp hx j
    rw [Pi.add_apply]
    by_cases hj : j = i
    · subst j
      rw [show n i = l - k from Function.update_self _ _ _] at h1
      rw [hli, Pi.single_eq_same]
      omega
    · rw [show n j = lengths T l j from Function.update_of_ne hj _ _] at h1
      rwa [Pi.single_eq_of_ne hj, add_zero]
  have hn : T * (((l:ℝ) - k) * l) ≤ (box n).card := by
    have h1 : (l:ℝ) - k ≤ ((l - k : ℕ) : ℝ) := Nat.sub_le_iff_le_add.mp le_rfl |> fun h => by
      have : (l:ℝ) ≤ ((l - k : ℕ) : ℝ) + k := by exact_mod_cast h
      linarith only [this]
    have h2 : ((box n).card : ℝ) = T * (((l - k : ℕ) : ℝ) * l) := by
      rw [card_box, Fin.prod_univ_three]
      rcases hi with rfl | rfl
      · change ((T * (l - k) * l : ℕ) : ℝ) = _
        push_cast
        ring
      · change ((T * l * (l - k) : ℕ) : ℝ) = _
        push_cast
        ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have := hn.trans hc
  linarith only [this]

/-- The transverse variation up to `q` steps. -/
theorem variation_boxTable (T l q : ℕ) :
    variation 1 2 q (boxTable T l) ≤ 4 * q ^ 2 * (T * l) := by
  have h (k : ℕ) (hk : k ∈ Finset.range q) :
      energy (shift (Pi.single 1 ((k + 1 : ℕ) : ℤ)) (boxTable T l) - boxTable T l) +
        energy (shift (Pi.single 2 ((k + 1 : ℕ) : ℤ)) (boxTable T l) - boxTable T l) ≤
          4 * q * (T * l) := by
    have h1 := energy_move_boxTable T l (k + 1) (i := 1) (Or.inl rfl)
    have h2 := energy_move_boxTable T l (k + 1) (i := 2) (Or.inr rfl)
    have h3 : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Finset.mem_range.mp hk
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ T * l)
    linarith only [h1, h2, h4]
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
