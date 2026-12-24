module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Compare

/-! The force on one amplitude grows with all other amplitudes. The ratio of the
partition functions at two values of one amplitude is therefore monotone in the
other amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Function
open Color (strain word abs_word_le word_nonneg hasDerivAt_mass update_nonneg')
open Mark (mass mass_pos signMean)

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {ℓ a b : V → ℝ}

theorem strain_mono (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, a i ≤ b i) (i : V) : strain J ℓ a i ≤ strain J ℓ b i := by
  have h0 (p : V → ℕ) : signMean J ℓ (word p) a ≤ signMean J ℓ (word p) b :=
    (le_abs_self _).trans (abs_word_le (fun i j => (abs_of_nonneg (hJ i j)).le)
      (fun i => (abs_of_nonneg (hℓ i)).le) (fun i => (abs_of_nonneg (ha i)).trans_le (h i)) p)
  exact add_le_add (mul_le_mul_of_nonneg_left (h0 _) (hℓ i)) (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul (h j) (h0 _) (word_nonneg hJ hℓ ha _)
      ((ha j).trans (h j))) (hJ i j))

/-- Lowering the amplitude at k costs a factor which grows with the amplitude at i. -/
theorem ratio_mono (hs : ∀ x y, J x y = J y x) (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i)
    (ha : ∀ i, 0 ≤ a i) {i k : V} (hik : i ≠ k) {r t : ℝ} (hr : r ∈ Set.Icc 0 (a k))
    (ht : t ∈ Set.Icc 0 (a i)) :
    mass J ℓ (update a i t) / mass J ℓ (update (update a i t) k r) ≤
      mass J ℓ a / mass J ℓ (update a k r) := by
  let c := update a k r
  let f (t : ℝ) := mass J ℓ (update a i t) / mass J ℓ (update c i t)
  have hc (t : ℝ) : update (update a i t) k r = update c i t := update_comm hik t r a
  have hd (t : ℝ) : HasDerivAt f (f t * (strain J ℓ (update a i t) i -
      strain J ℓ (update c i t) i)) t := by
    have h1 := hasDerivAt_mass hs ℓ (update a i t) i
    have h2 := hasDerivAt_mass hs ℓ (update c i t) i
    simp only [update_idem, update_self] at h1 h2
    have hz := (mass_pos (J := J) (ℓ := ℓ) (update c i t)).ne'
    refine (h1.div h2 hz).congr_deriv ?_
    simp only [f]
    field_simp
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have ht' : 0 ≤ t := le_of_lt ht
    rw [(hd t).deriv]
    refine mul_nonneg (div_nonneg (mass_pos _).le (mass_pos _).le) (sub_nonneg.mpr
      (strain_mono hJ hℓ (update_nonneg' (update_nonneg' ha hr.1) ht') (fun j => ?_) i))
    by_cases hj : j = i
    · subst hj
      simp
    · rw [update_of_ne hj, update_of_ne hj]
      by_cases hk : j = k
      · subst hk
        simpa [c] using hr.2
      · simp [hk]
  have h := hm (Set.mem_Ici.mpr ht.1) (Set.mem_Ici.mpr (ha i)) ht.2
  have he : update c i (a i) = c := by
    have : c i = a i := update_of_ne hik _ _
    rw [← this, update_eq_self]
  simpa only [f, update_eq_self, he, hc] using h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
