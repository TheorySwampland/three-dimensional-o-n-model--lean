module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Defect
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.LeafBound
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Pendant
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Shift
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Reading

/-! The defect inequality, the comparison of a pendant with its lattice spin, and the
lower bound of the magnetization by the field, research/critical-state/work/moderate.md, section 一. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

open LeeYang PhaseDiagram

variable {N : ℕ+} {a b : Fin N}

/-- Item 6. -/
theorem pendantBound (hab : a ≠ b) (β : ℝ) (j : Fin N) : PendantBound hab β j := by
  refine ⟨Compare.response N, 2 * Real.exp 4, Compare.response_pos N, by positivity,
    fun k s h hs hs1 hh hh1 S x hx σ => ?_⟩
  have hH := continuous_dyadic β a b k s h
  have hj : Continuous fun t : Spin N => t.val j := Compare.continuous_coordinate j
  have hv := continuous_coordinate (N := N) (I := Vertex (DyadicTorus k)) (.inl x) j
  let g (η : Vertex (DyadicTorus k) → Spin N) : ℝ :=
    Compare.leaf a b s h (fun t => t.val j) (η (.inl x)) -
      Compare.response N * coordinate (.inl x) j η
  have hl : Continuous fun η : Vertex (DyadicTorus k) → Spin N =>
      Compare.leaf a b s h (fun t => t.val j) (η (.inl x)) :=
    (Compare.continuous_leaf s h hj).comp (continuous_apply (Sum.inl x))
  have hr : Continuous fun η : Vertex (DyadicTorus k) → Spin N =>
      Compare.response N * coordinate (.inl x) j η := hv.const_mul _
  have hg : Continuous g := hl.sub hr
  have hb (η : Vertex (DyadicTorus k) → Spin N) : |g η| ≤ 2 * Real.exp 4 * (h + s) := by
    have h1 := Compare.abs_leaf_sub_le hab hs hs1 hh.le hh1 hj
      (fun t => Compare.abs_coordinate_le t j) (η (.inl x))
    rwa [Compare.leaf_zero] at h1
  have h1 := Compare.look_leaf (β := β) (p := dyadicProjection k) (s := s) (h := h) hj
    (G := fun _ => 1) continuous_const (fun _ _ => rfl) hab hx σ
  simp only [one_mul] at h1
  have h2 : look hab (dyadicAction β a b k s h) (coordinate (.inr x) j) S σ =
      look hab (dyadicAction β a b k s h)
        (fun η => g η + Compare.response N * coordinate (.inl x) j η) S σ := by
    refine h1.trans (congrArg (fun F => look hab (dyadicAction β a b k s h) F S σ)
      (funext fun η => ?_))
    simp only [g, sub_add_cancel]
  rw [h2, Record.look_add hab hH hg hr, Record.look_const_mul,
    add_sub_cancel_right]
  exact Record.abs_look_le hab hH hg hb σ

/-- Item 4, the last bound. -/
theorem levelBound (hab : a ≠ b) {β : ℝ} (hβ : 0 ≤ β) : LevelBound β a b := by
  refine ⟨1 / ((N : ℕ) + 1), by positivity, fun k s h hs _ hh hh1 => ?_⟩
  have hH := continuous_dyadic β a b k s h
  let v : Vertex (DyadicTorus k) := .inr 0
  let W := mean (dyadicAction β a b k s h) fun σ => (σ v).val b ^ 2
  let M := level β a b k s h
  have hsq (j : Fin N) : Continuous fun σ : Vertex (DyadicTorus k) → Spin N => (σ v).val j ^ 2 :=
    (continuous_coordinate v j).pow 2
  have hM : 0 ≤ M := Compare.pendant_first_nonneg hab hβ hs hh.le (dyadicProjection k) v
  have hM1 : M ≤ 1 := LayerBridge.Capacity.mean_le hH (continuous_coordinate v a)
    fun σ => (abs_le.mp (abs_coordinate_le v a σ)).2
  have h1 (j : Fin N) : mean (dyadicAction β a b k s h) (fun σ => (σ v).val j ^ 2) ≤
      W + if j = a then M ^ 2 else 0 := by
    by_cases ha : j = a
    · subst ha
      have h2 : mean (dyadicAction β j b k s h) (fun σ => (σ v).val j ^ 2 - (σ v).val b ^ 2) ≤
          M ^ 2 := Compare.pendant_split_le hab hβ hs hh.le (dyadicProjection k) v
      rw [LayerBridge.Capacity.mean_sub _ (hsq j) (hsq b) hH] at h2
      rw [ite_eq_left rfl]
      exact sub_le_iff_le_add'.mp h2
    · rw [ite_eq_right ha, add_zero]
      by_cases hb : j = b
      · rw [hb]
      · exact Compare.pendant_outer_le hab hβ hs hh.le (dyadicProjection k) ha hb v
  have h3 : 1 ≤ (N : ℕ) * W + M ^ 2 := by
    have h4 : mean (dyadicAction β a b k s h) (fun σ => ∑ j, (σ v).val j ^ 2) = 1 := by
      have h5 (σ : Vertex (DyadicTorus k) → Spin N) : ∑ j, (σ v).val j ^ 2 = 1 := by
        have h6 := EuclideanSpace.real_norm_sq_eq (σ v).val
        rwa [norm_eq_of_mem_sphere, one_pow, eq_comm] at h6
      rw [show (fun σ : Vertex (DyadicTorus k) → Spin N => ∑ j, (σ v).val j ^ 2) =
        fun _ => 1 from funext h5]
      exact LayerBridge.Capacity.mean_const hH 1
    rw [Compare.mean_sum hH _ fun j _ => hsq j] at h4
    have h5 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
    rw [h4, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)] at h5
    exact h5
  have h4 : h * W ≤ M := by
    have h5 := Compare.pendant_ward hab hβ hs hh.le (dyadicProjection k) v
    have h6 := Finset.single_le_sum (f := fun y => mean (dyadicAction β a b k s h)
      fun σ => (σ v).val b * (σ (.inr y)).val b)
      (fun y _ => Compare.pendant_empty_nonneg hab hβ hs hh.le (dyadicProjection k) v (.inr y))
      (Finset.mem_univ 0)
    have h7 : W = mean (dyadicAction β a b k s h)
        fun σ => (σ v).val b * (σ (.inr 0)).val b := by simp only [W, v, sq]
    rw [h7]
    exact (mul_le_mul_of_nonneg_left h6 hh.le).trans_eq h5
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (N : ℕ))
  have h6 : M ^ 2 ≤ M := by nlinarith
  change h ≤ ((N : ℕ) + 1) * M
  nlinarith [mul_le_mul_of_nonneg_left h3 hh.le, mul_le_mul_of_nonneg_left h6 hh.le]

/-- Item 5. -/
theorem defectBound (hab : a ≠ b) {β : ℝ} (hβ : 0 ≤ β) {c : Fin N} (hca : c ≠ a) (hcb : c ≠ b) :
    DefectBound hab β c := by
  intro k s h hs _ hh _ S x _ σ
  have he := Compare.easy_pendant (T := DyadicTorus k) hab hβ hs hh.le
  obtain ⟨h1, h2⟩ := Compare.look_minor he source (sink (dyadicProjection k)) S σ hca hcb (.inr x)
  have h3 := Compare.look_first_nonneg he source (sink (dyadicProjection k)) S σ (.inr x)
  rw [← Compare.pendantAction_eq] at h1 h2 h3
  refine ⟨h3, ?_, h1⟩
  unfold defect
  exact h2.trans (add_le_add_right (le_mul_of_one_le_left (sq_nonneg _) one_le_two) _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
