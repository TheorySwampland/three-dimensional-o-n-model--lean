module

public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Sparse
public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Increment

/-! Decay of the squared readings and the factorization of sparse windows.
The windows are inserted one at a time. Every new window meets a small
total covariance with those already present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed

open MeasureTheory LeeYang

variable {N : ℕ+} {β h : ℝ}

theorem hasMixedDecay (hd : HasDecay N β) : HasMixedDecay N β := by
  intro κ hκ
  have p11 := hasPower_one hd
  have p21 := p11.square
  have p12 := p21.swap
  have p22 := p12.square
  obtain ⟨c1, C1, hc1, hC1, h1⟩ := p11 κ hκ
  obtain ⟨c2, C2, hc2, hC2, h2⟩ := p21 κ hκ
  obtain ⟨c3, C3, hc3, hC3, h3⟩ := p12 κ hκ
  obtain ⟨c4, C4, hc4, hC4, h4⟩ := p22 κ hκ
  let c := min (min c1 c2) (min c3 c4)
  let C := C1 + C2 + C3 + C4
  have hw {c' C' d : ℝ} (hd : 0 ≤ d) (hc : c ≤ c') (hC : C' ≤ C) (hC' : 0 < C') :
      C' * Real.exp (-(c' * d)) ≤ C * Real.exp (-(c * d)) :=
    mul_le_mul hC (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc hd)))
      (Real.exp_pos _).le (hC'.le.trans hC)
  refine ⟨c, C, by positivity, by positivity,
    fun a e hae Λ w A hA x y j k hj hk m hm n hn => ?_⟩
  have hl := length_nonneg (x.val - y.val)
  have hm' : m = 1 ∨ m = 2 := by obtain ⟨_, _⟩ := hm; omega
  have hn' : n = 1 ∨ n = 2 := by obtain ⟨_, _⟩ := hn; omega
  rcases hm' with rfl | rfl <;> rcases hn' with rfl | rfl
  · exact (h1 a e hae Λ w A hA x y j k hj hk).trans (hw hl
      ((min_le_left _ _).trans (min_le_left _ _)) (by simp only [C]; linarith) hC1)
  · exact (h3 a e hae Λ w A hA x y j k hj hk).trans (hw hl
      ((min_le_right _ _).trans (min_le_left _ _)) (by simp only [C]; linarith) hC3)
  · exact (h2 a e hae Λ w A hA x y j k hj hk).trans (hw hl
      ((min_le_left _ _).trans (min_le_right _ _)) (by simp only [C]; linarith) hC2)
  · exact (h4 a e hae Λ w A hA x y j k hj hk).trans (hw hl
      ((min_le_right _ _).trans (min_le_right _ _)) (by simp only [C]; linarith) hC4)

theorem hasDecoupling (hm : HasMixedDecay N β) (hh : 0 < h) : HasDecoupling N β h := by
  classical
  obtain ⟨c, hc, hb⟩ := covariance_window_le hm (half_pos hh)
  intro a e hae r hr hrh S z l hw δ hδ
  obtain ⟨K, hK, hb⟩ := hb S r
  obtain ⟨m, hm⟩ := exists_tail hc (div_pos hδ hK)
  refine ⟨max m (2 * spread S + 1), fun Λ T hT => ?_⟩
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have ih := ih fun y hy y' hy' => hT y (Finset.mem_insert_of_mem hy) y'
      (Finset.mem_insert_of_mem hy')
    let H := action β Λ (axial e h) 0
    let F := source Λ (∑ y ∈ T, moved y z) (∑ y ∈ T, moved y l)
    let G := source Λ (moved x z) (moved x l)
    have hsep : ∀ y ∈ insert x T, ∀ y' ∈ insert x T, y ≠ y' → 2 * spread S < length (y - y') :=
      fun y hy y' hy' hn => (lt_add_one _).trans_le ((le_max_right _ _).trans (hT y hy y' hy' hn))
    have hF : F = fun η => ∑ y ∈ T, source Λ (moved y z) (moved y l) η :=
      source_sum Λ T (fun y => moved y z) fun y => moved y l
    have hcov : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
        |covariance (fun η => H η + s * F η + t * G η) F G| ≤ δ := by
      intro s hs t ht
      let θ (y : Site) := if y = x then t else s
      have hθ (y : Site) : θ y ∈ Set.Icc (0:ℝ) 1 := by
        unfold θ
        split_ifs
        exacts [ht, hs]
      have hA := admissible_sparse hae hr hrh hw hsep hθ
      have hsum (g : Profile N) : ∑ y ∈ insert x T, θ y • moved y g =
          s • (∑ y ∈ T, moved y g) + t • moved x g := by
        rw [Finset.sum_insert hx, Finset.smul_sum, add_comm]
        refine congrArg₂ _ (Finset.sum_congr rfl fun y hy => ?_) (by simp [θ])
        rw [show θ y = s from ite_eq_right (ne_of_mem_of_not_mem hy hx)]
      rw [hsum, hsum] at hA
      have hact : (fun η => H η + s * F η + t * G η) = action β Λ
          (axial e h + (s • (∑ y ∈ T, moved y z) + t • moved x z))
          (s • (∑ y ∈ T, moved y l) + t • moved x l) := by
        funext η
        rw [← zero_add (s • (∑ y ∈ T, moved y l) + t • moved x l), action_add, source_add,
          source_smul, source_smul, add_assoc]
      rw [hact, hF, covariance_sum_left (continuous_action _ _ _ _) (continuous_source _ _ _) T
        fun y => continuous_source _ _ _]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ =>
        hb a e hae z l hw Λ _ _ hA y x).trans ?_)
      rw [← Finset.mul_sum, ← le_div_iff₀' hK]
      refine hm x T fun y hy => (le_max_left _ _).trans (hT y (Finset.mem_insert_of_mem hy) x
        (Finset.mem_insert_self x T) (ne_of_mem_of_not_mem hy hx))
    have hi := log_partition_increment (continuous_action β Λ (axial e h) 0)
      (continuous_source Λ _ _) (continuous_source Λ _ _) hcov
    have e1 (g q : Profile N) : (fun η => H η + source Λ g q η) = action β Λ (axial e h + g) q :=
      funext fun η => by rw [← action_add, zero_add]
    have e2 : (fun η => H η + F η + G η) =
        action β Λ (axial e h + ∑ y ∈ insert x T, moved y z) (∑ y ∈ insert x T, moved y l) := by
      funext η
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ← zero_add (moved x l + _), action_add,
        source_add]
      simp only [H, F, G]
      ring
    rw [e1, e1, e2] at hi
    rw [Finset.sum_insert (f := fun y => gain β e h Λ (moved y z) (moved y l) + δ) hx]
    simp only [gain, pressure] at ih ⊢
    linarith only [hi, ih]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed
end
