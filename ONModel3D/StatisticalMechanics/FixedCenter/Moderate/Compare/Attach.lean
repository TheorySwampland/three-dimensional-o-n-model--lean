module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Stable

/-! Comparison of a reading of a pendant with the reading of its lattice spin, in the
full law and in the law with given outer projections of other sites,
research/critical-state/work/moderate.md, section 1, item 6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram

theorem look_sub {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N} (hab : a ≠ b)
    {H F G : (I → Spin N) → ℝ} (hH : Continuous H) (hF : Continuous F) (hG : Continuous G)
    (S : Finset I) (σ : I → Spin N) :
    look hab H (fun η => F η - G η) S σ = look hab H F S σ - look hab H G S σ := by
  have h1 := Record.look_add hab (S := S) (G := fun η => (-1:ℝ) * G η) hH hF
    (continuous_const.mul hG) σ
  rw [Record.look_const_mul] at h1
  simp only [neg_one_mul, ← sub_eq_add_neg] at h1
  exact h1

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b : Fin N}
  {β s h : ℝ} (hab : a ≠ b) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (p : Site →+ T)
include hs hs1 hh hh1

/-- Every bounded reading of a pendant, given outer projections of other sites. -/
theorem look_attach_reading {S : Finset (Vertex T)} {x : T} (hx : .inr x ∉ S) {f : Spin N → ℝ}
    (hf : Continuous f) (h1 : ∀ t, |f t| ≤ 1) (σ : Vertex T → Spin N) :
    |look hab (pendantAction β p a b s h) (fun η => f (η (.inr x))) S σ -
      look hab (pendantAction β p a b s h) (fun η => leaf a b 0 0 f (η (.inl x))) S σ| ≤
        2 * Real.exp 4 * (h + s) := by
  have hH := continuous_pendant β p a b s h
  have hc : Continuous fun _ : Vertex T → Spin N => (1:ℝ) := continuous_const
  have h2 : look hab (pendantAction β p a b s h) (fun η => f (η (.inr x))) S σ =
      look hab (pendantAction β p a b s h) (fun η => leaf a b s h f (η (.inl x))) S σ := by
    simpa only [one_mul] using look_leaf β p s h hf hc (fun _ _ => rfl) hab hx σ
  have cl (s h : ℝ) : Continuous fun η : Vertex T → Spin N => leaf a b s h f (η (.inl x)) :=
    (continuous_leaf s h hf).comp (continuous_apply _)
  rw [h2, ← look_sub hab hH (cl s h) (cl 0 0)]
  exact Record.abs_look_le hab hH ((cl s h).sub (cl 0 0)) (fun η =>
    abs_leaf_sub_le hab hs hs1 hh hh1 hf h1 _) σ

/-- Item 6 for the conditional mean. -/
theorem look_attach {S : Finset (Vertex T)} {x : T} (hx : .inr x ∉ S) (k : Fin N)
    (σ : Vertex T → Spin N) :
    |look hab (pendantAction β p a b s h) (fun η => (η (.inr x)).val k) S σ -
      response N * look hab (pendantAction β p a b s h) (fun η => (η (.inl x)).val k) S σ| ≤
        2 * Real.exp 4 * (h + s) := by
  have h1 := look_attach_reading (β := β) hab hs hs1 hh hh1 p hx (continuous_coordinate k)
    (fun t => abs_coordinate_le t k) σ
  simpa only [leaf_zero, Record.look_const_mul] using h1

include hab in
/-- Every bounded reading of a pendant in the full law. -/
theorem mean_attach_reading (x : T) {f : Spin N → ℝ} (hf : Continuous f) (h1 : ∀ t, |f t| ≤ 1) :
    |mean (pendantAction β p a b s h) (fun η => f (η (.inr x))) -
      mean (pendantAction β p a b s h) (fun η => leaf a b 0 0 f (η (.inl x)))| ≤
        2 * Real.exp 4 * (h + s) := by
  have hH := continuous_pendant β p a b s h
  have hc : Continuous fun _ : Vertex T → Spin N => (1:ℝ) := continuous_const
  have h2 : mean (pendantAction β p a b s h) (fun η => f (η (.inr x))) =
      mean (pendantAction β p a b s h) fun η => leaf a b s h f (η (.inl x)) := by
    simpa only [one_mul] using mean_leaf β p s h hf hc (fun _ _ => rfl)
  have cl (s h : ℝ) : Continuous fun η : Vertex T → Spin N => leaf a b s h f (η (.inl x)) :=
    (continuous_leaf s h hf).comp (continuous_apply _)
  rw [h2, ← LayerBridge.Capacity.mean_sub _ (cl s h) (cl 0 0) hH]
  exact LayerBridge.Capacity.abs_mean_le hH ((cl s h).sub (cl 0 0)) fun η =>
    abs_leaf_sub_le hab hs hs1 hh hh1 hf h1 _

include hab in
/-- Item 6 for the mean. -/
theorem mean_attach (x : T) (k : Fin N) :
    |mean (pendantAction β p a b s h) (fun η => (η (.inr x)).val k) -
      response N * mean (pendantAction β p a b s h) (fun η => (η (.inl x)).val k)| ≤
        2 * Real.exp 4 * (h + s) := by
  have h1 := mean_attach_reading (β := β) hab hs hs1 hh hh1 p x (continuous_coordinate k)
    fun t => abs_coordinate_le t k
  simpa only [leaf_zero, LayerBridge.Capacity.mean_const_mul] using h1

omit hs hs1 hh hh1 in
/-- A square of a coordinate has conditional mean bounded below at every pendant. -/
theorem leaf_sq_ge (hab : a ≠ b) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (k : Fin N) (u : Spin N) :
    Real.exp (-6) / (N : ℕ) ≤ leaf a b s h (fun t => t.val k ^ 2) u := by
  have cw := continuous_weight a b s h u
  have hb (t : Spin N) : -3 ≤ pull a b s h u t ∧ pull a b s h u t ≤ 3 := by
    have h1 := abs_le.mp (abs_pull_sub_le hab hs hh u t)
    have h2 := abs_le.mp (abs_inner_le_one u t)
    rw [pull_zero] at h1
    exact ⟨by linarith only [h1.1, h2.1, hs1, hh1], by linarith only [h1.2, h2.2, hs1, hh1]⟩
  have h1 : ∫ t, Real.exp (pull a b s h u t) ∂sphereLaw N ≤ Real.exp 3 := by
    refine (integral_mono (sphere_integrable cw) (integrable_const (Real.exp 3)) fun t =>
      Real.exp_le_exp.mpr (hb t).2).trans_eq (by simp)
  have h2 : Real.exp (-3) * (1 / (N : ℕ)) ≤
      ∫ t : Spin N, t.val k ^ 2 * Real.exp (pull a b s h u t) ∂sphereLaw N := by
    rw [← integral_coordinate_sq k, ← integral_const_mul]
    refine integral_mono (sphere_integrable (continuous_const.mul ((continuous_coordinate k).pow 2)))
      (sphere_integrable (((continuous_coordinate k).pow 2).mul cw)) fun t => ?_
    change Real.exp (-3) * t.val k ^ 2 ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb t).1) (sq_nonneg _)
  rw [leaf, le_div_iff₀ (weight_pos a b s h u)]
  refine (mul_le_mul_of_nonneg_left h1 (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))).trans
    ((le_of_eq ?_).trans h2)
  rw [div_mul_eq_mul_div, ← Real.exp_add, mul_one_div]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
