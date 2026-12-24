module

public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Window

/-! Sum the bounds for single sites over two translated windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed

open MeasureTheory LeeYang

variable {N : ℕ+} {β r κ : ℝ} {S : Finset Site} {a : Fin N} {z l : Profile N}

/-- The total size of a finite window. -/
def spread (S : Finset Site) : ℝ := ∑ s ∈ S, length s

theorem length_le_spread {x : Site} (hx : x ∈ S) : length x ≤ spread S :=
  Finset.single_le_sum (fun s _ => length_nonneg s) hx

theorem spread_nonneg (S : Finset Site) : 0 ≤ spread S :=
  Finset.sum_nonneg fun s _ => length_nonneg s

theorem distance_le {x y u v : Site} (hu : u - x ∈ S) (hv : v - y ∈ S) :
    length (x - y) ≤ length (u - v) + 2 * spread S := by
  have h1 := length_triangle (u - v) ((x - u) + (v - y))
  have h2 := length_triangle (x - u) (v - y)
  rw [show u - v + (x - u + (v - y)) = x - y by abel] at h1
  rw [length_comm x u] at h2
  linarith only [h1, h2, length_le_spread hu, length_le_spread hv]

variable {Λ : Finset Site}

theorem term_zero (hw : IsWindow a r S z l) {x : Site} {p : ↥Λ × Fin N}
    (h : ¬ (p.1.val - x ∈ S ∧ p.2 ≠ a)) : term (moved x z) (moved x l) p = 0 := by
  funext η
  have he : z (p.1.val - x) p.2 = 0 ∧ l (p.1.val - x) p.2 = 0 := by
    by_cases hs : p.1.val - x ∈ S
    · obtain hp : p.2 = a := by
        by_contra hp
        exact h ⟨hs, hp⟩
      rw [hp]
      exact ⟨hw.axis_field _, hw.axis_pin _⟩
    · rw [hw.field_support _ hs, hw.pin_support _ hs]
      exact ⟨rfl, rfl⟩
  simp only [term, moved, he.1, he.2, zero_mul, sub_zero, Pi.zero_apply]

theorem card_support_le (Λ S : Finset Site) (a : Fin N) (x : Site) :
    ((Finset.univ.filter fun p : ↥Λ × Fin N => p.1.val - x ∈ S ∧ p.2 ≠ a).card : ℝ) ≤
      S.card * N := by
  classical
  have h : (Finset.univ.filter fun p : ↥Λ × Fin N => p.1.val - x ∈ S ∧ p.2 ≠ a) ⊆
      (Finset.univ.filter fun u : ↥Λ => u.val - x ∈ S) ×ˢ Finset.univ := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩, Finset.mem_univ _⟩
  have h1 := (Finset.card_le_card h).trans_eq (Finset.card_product _ _)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  exact_mod_cast h1.trans (Nat.mul_le_mul_right _ (card_translate_le Λ S x))

theorem covariance_window_le (hm : HasMixedDecay N β) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Site) (r : ℝ), ∃ K : ℝ, 0 < K ∧
      ∀ a e : Fin N, a ≠ e → ∀ z l : Profile N, IsWindow a r S z l →
      ∀ (Λ : Finset Site) (w A : Profile N), Admissible a e κ w A → ∀ x y : Site,
        |covariance (action β Λ w A) (source Λ (moved x z) (moved x l))
          (source Λ (moved y z) (moved y l))| ≤ K * Real.exp (-(c * length (x - y))) := by
  classical
  obtain ⟨c, C, hc, hC, hb⟩ := hm κ hκ
  refine ⟨c, hc, fun S r => ⟨(S.card * N)^2 * (4 * r^2 * (C * Real.exp (c * (2 * spread S)))) + 1,
    by positivity, fun a e hae z l hw Λ w A hA x y => ?_⟩⟩
  have hH := continuous_action β Λ w A
  let P (x : Site) := Finset.univ.filter fun p : ↥Λ × Fin N => p.1.val - x ∈ S ∧ p.2 ≠ a
  let E := Real.exp (-(c * length (x - y)))
  have hE : 0 < E := Real.exp_pos _
  have hs (x : Site) : source Λ (moved x z) (moved x l) =
      fun η => ∑ p ∈ P x, term (moved x z) (moved x l) p η := by
    rw [source_eq]
    funext η
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
    rw [term_zero hw fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
    rfl
  have ht (x : Site) (p : ↥Λ × Fin N) := continuous_term (moved x z) (moved x l) p
  have hr (x : Site) (p : ↥Λ × Fin N) : |moved x z p.1.val p.2| ≤ r ∧ |moved x l p.1.val p.2| ≤ r :=
    ⟨hw.field_le _ _, by
      rw [abs_of_nonneg (show 0 ≤ moved x l p.1.val p.2 from (hw.pin_mem _ _).1)]
      exact (hw.pin_mem _ _).2⟩
  have h1 (p) (hp : p ∈ P x) (q) (hq : q ∈ P y) : |covariance (action β Λ w A)
      (term (moved x z) (moved x l) p) (term (moved y z) (moved y l) q)| ≤
        4 * r^2 * (C * Real.exp (c * (2 * spread S))) * E := by
    obtain ⟨hp, hpa⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨hq, hqa⟩ := (Finset.mem_filter.mp hq).2
    rw [mul_assoc, mul_assoc C, ← Real.exp_add]
    refine covariance_term_le (hr x p).1 (hr x p).2 (hr y q).1 (hr y q).2 fun m hm n hn => ?_
    refine (hb a e hae Λ w A hA p.1 q.1 p.2 q.2 hpa hqa m hm n hn).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    have hd := mul_le_mul_of_nonneg_left (distance_le hp hq) hc.le
    linarith only [hd]
  have hq0 : 0 ≤ 4 * r^2 * (C * Real.exp (c * (2 * spread S))) * E := by positivity
  rw [hs x, hs y, covariance_sum_left hH (continuous_finsetSum _ fun q _ => ht y q) _ (ht x)]
  have h2 (p) (hp : p ∈ P x) : |covariance (action β Λ w A) (term (moved x z) (moved x l) p)
      (fun η => ∑ q ∈ P y, term (moved y z) (moved y l) q η)| ≤
        (P y).card • (4 * r^2 * (C * Real.exp (c * (2 * spread S))) * E) := by
    rw [covariance_sum_right hH (ht x p) _ (ht y)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ (h1 p hp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h2).trans ?_)
  rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (card_support_le Λ S a x)
    (card_support_le Λ S a y) (Nat.cast_nonneg _) (by positivity)) hq0).trans ?_
  change _ ≤ ((S.card * N)^2 * (4 * r^2 * (C * Real.exp (c * (2 * spread S)))) + 1) * E
  linarith only [hE]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed
end
