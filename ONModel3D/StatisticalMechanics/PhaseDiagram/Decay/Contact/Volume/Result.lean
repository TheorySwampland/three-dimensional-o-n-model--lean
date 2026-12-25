module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Volume.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Transfer.Result

/-! The contact of four charges against the deficit of the window,
summable/contact.md (1), from the finite-graph comparison and the spectral bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j k : Fin N}

/-- The optimization over the field strength: `p` is the excess of the contact over the
error, `y` the product of the deficit and the root of the logarithm. -/
theorem square_le {α p y K L : ℝ} (hα : 0 ≤ α) (hy : 0 ≤ y) (hL : 0 ≤ L) (h1 : α ≤ p + 50 * K * y) (h2 : p ^ 2 ≤ L * y) (h3 : α ≤ K) :
    α ^ 2 ≤ (2 * L + 5000 * K ^ 2) * y := by
  rcases le_or_gt y 1 with h | h
  · have hy2 : y ^ 2 ≤ y := by rw [sq]; exact mul_le_of_le_one_left hy h
    calc α ^ 2 ≤ (p + 50 * K * y) ^ 2 := pow_le_pow_left₀ hα h1 2
      _ ≤ 2 * p ^ 2 + 5000 * K ^ 2 * y ^ 2 := by nlinarith [sq_nonneg (p - 50 * K * y)]
      _ ≤ 2 * (L * y) + 5000 * K ^ 2 * y := by gcongr
      _ = _ := by ring
  · calc α ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hα h3 2
      _ ≤ K ^ 2 * y := le_mul_of_one_le_right (sq_nonneg K) h.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg K]) hy

/-- summable/contact.md (1), with one constant for all scales and windows. -/
theorem contact_of (hs : Split N) (hp : Spectral N) (h : Threshold.BoundaryState β ν)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℕ, 1 ≤ R → ∀ f : Site → ℝ, IsWindow M R f →
      ∀ B : Finset Site, (∀ x ∈ B, c / √R ^ 5 ≤ f x) →
        (touch ν.toMeasure i j (box (M * R)) f B / R) ^ 2 ≤
          K * √(1 + Real.log R) * deficit ν.toMeasure i j (box (M * R)) f := by
  obtain ⟨C₀, hC₀, hb₀⟩ := state_bounds hp h
  obtain ⟨C₁, hC₁, hc₁⟩ := state_contact hs h
  obtain ⟨K, hK, hE⟩ := exists_estimates (i := i) (j := j) (k := k) C₀ h M hc
  -- the spectral constant may be taken at least one
  set C := max C₀ 1 with hCdef
  have hC : 1 ≤ C := le_max_right _ _
  set L := C₁ * (2048 * C ^ 4 * K ^ 2 * (K + K ^ 2 + 2 * K ^ 3)) with hL
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hL0 : 0 ≤ L := by positivity
  refine ⟨2 * L + 5000 * K ^ 2, by positivity, fun R hR f hf B hl => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hB : B ⊆ box (M * R) := by
    intro x hx
    by_contra hn
    have := hl x hx
    rw [hf.support x hn] at this
    exact absurd this (not_le.mpr (div_pos hc (pow_pos (Real.sqrt_pos.mpr hR0) 5)))
  have hb := hb₀ i j k hij hik hjk (box (M * R))
  have he := hE R hR hb f hf B hB hl
  have hb' : Bounds C ν.toMeasure i j k (box (M * R)) := by
    have hCC : C₀ ≤ C := le_max_left _ _
    refine { hb with
      lateral_le := fun f hf t ht x y => (hb.lateral_le f hf t ht x y).trans
        (mul_le_mul_of_nonneg_right hCC ?_)
      core_lateral := fun f hf a t ha ht x y => (hb.core_lateral f hf a t ha ht x y).trans
        (mul_le_mul_of_nonneg_right hCC ?_) }
    · exact add_nonneg (hb.kernel_nonneg x y) (mul_nonneg (sq_nonneg t)
        (mul_nonneg (hb.reach_nonneg f hf x) (hb.reach_nonneg f hf y)))
    · exact pow_nonneg (add_nonneg (hb.lateral_nonneg f hf t ht x y) (by positivity)) 4
  set H := 1 + Real.log R with hH
  have hH1 : 1 ≤ H := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hR))
  set w := √H with hw
  have hw1 : 1 ≤ w := Real.one_le_sqrt.mpr hH1
  have hw2 : w ^ 2 = H := Real.sq_sqrt (zero_le_one.trans hH1)
  have hw0 : 0 < w := zero_lt_one.trans_le hw1
  set D := deficit ν.toMeasure i j (box (M * R)) f with hD
  have hD0 : 0 ≤ D := by
    rw [hD, ← loss_sum]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hf.nonneg x) (hb.loss_nonneg f hf.nonneg x)
  set A := touch ν.toMeasure i j (box (M * R)) f B
  set E := leak ν.toMeasure i j (box (M * R)) f B
  have ht : 0 < √w := Real.sqrt_pos.mpr hw0
  have ht2 : √w ^ 2 = w := Real.sq_sqrt hw0.le
  have ht4 : √w ^ 4 = w ^ 2 := by rw [show √w ^ 4 = (√w ^ 2) ^ 2 by ring, ht2]
  have hmain : w * max 0 (A - 50 * w * E) ^ 2 ≤ L * w ^ 2 * D * R ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a, ha, hs⟩ := exists_total hC hK hR hb' hf.nonneg hB he ht
      (show 0 < ε / (C₁ * D + 1) by positivity)
    have hx := hc₁ i j k hij hik hjk (box (M * R)) f hf.nonneg B (√w) ht a ha
    rw [ht2] at hx
    refine hx.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
    rw [mul_add, ht2, ht4, ← hH, ← hw2]
    refine add_le_add ?_ ?_
    · have hq : K * w ^ 2 + w * K ^ 2 + 2 * (w ^ 2 * K ^ 3) ≤ (K + K ^ 2 + 2 * K ^ 3) * w ^ 2 := by
        have : w ≤ w ^ 2 := le_self_pow₀ hw1 (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg K)]
      calc _ ≤ C₁ * D * (2048 * C ^ 4 * K ^ 2 * R ^ 2 * ((K + K ^ 2 + 2 * K ^ 3) * w ^ 2)) := by
            gcongr
        _ = _ := by rw [hL]; ring
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hC₁ hD0]
  have h2 : (max 0 (A - 50 * w * E) / R) ^ 2 ≤ L * (w * D) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hw0
    exact hmain.trans_eq (by ring)
  have h1 : A / R ≤ max 0 (A - 50 * w * E) / R + 50 * K * (w * D) := by
    rw [div_add' _ _ _ hR0.ne']
    refine div_le_div_of_nonneg_right ?_ hR0.le
    have hm := le_max_right 0 (A - 50 * w * E)
    have hl := mul_le_mul_of_nonneg_left he.leak (show 0 ≤ 50 * w by positivity)
    linarith
  have h3 : A / R ≤ K := (div_le_iff₀ hR0).mpr he.touch
  have h0 : 0 ≤ A / R := div_nonneg (touch_nonneg h hij _ hf.nonneg B) hR0.le
  exact (square_le h0 (mul_nonneg hw0.le hD0) hL0 h1 h2 h3).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
