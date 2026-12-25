module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Local

/-! Two windows off the origin with separated supports do not interact when one of them and
both windows near the origin carry a Laplacian: summable/double.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Metric Finset
open scoped ContDiff Laplacian

variable {S : Form} {p q u k : Space → ℝ}

/-- One point near the origin and two different points off the origin. -/
theorem outer_center (hS : Positive S) (hl : Lone S) {c y z : Space} (hc : c ≠ y) (hz : y ≠ z) :
    ∃ r > 0, ∀ p q u k, Smooth p → Smooth q → Smooth u → Smooth k → tsupport p ⊆ ball c r →
      tsupport q ⊆ ball c r → tsupport u ⊆ ball y r → tsupport k ⊆ ball z r →
      S (Δ p) (Δ q) (Δ u) k = 0 := by
  have hd {f : Space → ℝ} {a : Space} {r : ℝ} (hf : tsupport f ⊆ ball a r) (x : Space)
      (hx : (Δ f) x ≠ 0) : x ∈ ball a r := hf (by_contra fun h => hx (laplacian_support h))
  have hs {f : Space → ℝ} {a : Space} {r : ℝ} (hf : tsupport f ⊆ ball a r) (x : Space)
      (hx : f x ≠ 0) : x ∈ ball a r := hf (subset_tsupport f hx)
  have alone {w : Space} (he : Extreme y c w c) : ∃ r > 0, ∀ p q u k, Smooth p → Smooth q →
      Smooth u → Smooth k → tsupport p ⊆ ball c r → tsupport q ⊆ ball c r → tsupport u ⊆ ball y r →
      tsupport k ⊆ ball w r → S (Δ p) (Δ q) (Δ u) k = 0 := by
    obtain ⟨r,hr,H⟩ := lone_center hl he
    exact ⟨r,hr,fun p q u k sp sq su sk bp bq bu bk => (hS.pair _ _ _ _).trans
      (H u p k (Δ q) su sp sk.window sq.laplacian.window bu bp (hs bk) (hd bq)).2⟩
  have hne {a b : Space} (h : a ≠ b) : ∃ i, a i ≠ b i := by
    by_contra h'
    push Not at h'
    exact h (PiLp.ext h')
  by_cases hy : ∃ i, Beyond (y i) (c i) (z i) (c i)
  · exact alone (extreme_of_beyond hy)
  · obtain ⟨i,hi⟩ := hne hz
    have hb : Beyond (z i) (c i) (c i) (y i) := by
      have h := not_exists.mp hy i
      unfold Beyond at h ⊢
      rcases lt_or_gt_of_ne hi with h1 | h1
      · have : c i ≤ y i := not_lt.mp fun h2 => h (.inr ⟨h2,h1,h2⟩)
        exact .inl ⟨by linarith,by linarith,h1⟩
      · have : y i ≤ c i := not_lt.mp fun h2 => h (.inl ⟨h2,h1,h2⟩)
        exact .inr ⟨by linarith,by linarith,h1⟩
    obtain ⟨l,h1⟩ := hne hc
    obtain ⟨r₀,h0,H⟩ := alone (w := c) (extreme_of_beyond ⟨l,by
      rcases lt_or_gt_of_ne h1 with h | h
      · exact .inl ⟨h,h,h⟩
      · exact .inr ⟨h,h,h⟩⟩)
    obtain ⟨r,hr,hrr,h⟩ := exterior_center hS hl (c := c) (d := c) (y := y) (w := c) ⟨l,by
      rcases lt_or_gt_of_ne h1 with h | h
      · exact .inr ⟨le_rfl,le_rfl,h.le⟩
      · exact .inl ⟨le_rfl,le_rfl,h.le⟩⟩ ⟨i,hb⟩ h0
    have hb (a : Space) : ball a r ⊆ ball a r₀ := ball_subset_ball hrr
    exact ⟨r,hr,fun p q u k sp sq su sk bp bq bu bk => h p q (Δ u) sp sq su.laplacian.window
      bp bq (hd bu) (fun f hf hs => H p q u f sp sq su hf (bp.trans (hb _)) (bq.trans (hb _))
        (bu.trans (hb _)) hs) k sk bk⟩

theorem outer_apart (hS : Positive S) (hl : Lone S) (sp : Smooth p) (sq : Smooth q)
    (su : Smooth u) (sk : Smooth k) (bp : ∀ x, p x ≠ 0 → ‖x‖ ≤ 1/8)
    (bq : ∀ x, q x ≠ 0 → ‖x‖ ≤ 1/8) (bu : ∀ x, u x ≠ 0 → 1 ≤ ‖x‖) (bk : ∀ x, k x ≠ 0 → 1 ≤ ‖x‖)
    (hd : Disjoint (tsupport u) (tsupport k)) : S (Δ p) (Δ q) (Δ u) k = 0 := by
  refine glue_four (T := fun p q u k => S (Δ p) (Δ q) (Δ u) k)
    (fun q h k _ _ _ I F hF => ?_) (fun p h k _ _ _ I F hF => ?_)
    (fun p q k _ _ _ I F hF => ?_) (fun p q h _ _ _ I F hF => ?_) sp sq su sk
    fun c hc d hd' y hy z hz => ?_
  · dsimp only
    rw [laplace_sum I fun i hi => (hF i hi).smooth]
    simp only [map_sum,LinearMap.sum_apply]
  · dsimp only
    rw [laplace_sum I fun i hi => (hF i hi).smooth]
    simp only [map_sum,LinearMap.sum_apply]
  · dsimp only
    rw [laplace_sum I fun i hi => (hF i hi).smooth]
    simp only [map_sum,LinearMap.sum_apply]
  · simp only [map_sum]
  by_cases hcd : c = d
  · subst hcd
    have h1 : c ≠ y := by
      rintro rfl
      linarith [near_support bp hc,far_support bu hy]
    obtain ⟨r,hr,H⟩ := outer_center hS hl h1 fun h : y = z =>
      Set.disjoint_left.mp hd hy (h ▸ hz)
    exact ⟨r,hr,fun p q u k hp hq hu hk => H p q u k hp.smooth hq.smooth hu.smooth hk.smooth
      hp.ball hq.ball hu.ball hk.ball⟩
  · have hr : 0 < dist c d := dist_pos.mpr hcd
    refine ⟨dist c d / 2,by positivity,fun p' q' u' k' hp hq hu hk => ?_⟩
    refine local_of_positive hS hl p' q' (Δ u') k' hp.smooth hq.smooth hu.smooth.laplacian hk.smooth
      (fun x hx => near_support bp (hp.sub (subset_tsupport p' hx)))
      (fun x hx => near_support bq (hq.sub (subset_tsupport q' hx)))
      ((ball_disjoint_ball (by linarith)).mono hp.ball hq.ball)
      (fun x hx => far_support bu (hu.sub (by_contra fun h => hx (laplacian_support h))))
      fun x hx => far_support bk (hk.sub (subset_tsupport k' hx))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
