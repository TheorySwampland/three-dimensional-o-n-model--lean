module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Exterior

/-! The two Laplacians of the pair near the origin only meet at one point: summable/double.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Metric Finset
open scoped ContDiff Laplacian

variable {S : Form} {p q h k : Space → ℝ}

theorem coordinate_ball {x c : Space} {r : ℝ} (hx : x ∈ ball c r) (l : Fin 3) :
    |x l - c l| ≤ r := by
  have : |x l - c l| ≤ ‖x - c‖ := by simpa using PiLp.norm_apply_le (x - c) l
  exact this.trans (mem_ball_iff_norm.mp hx).le

/-- When the form vanishes with the last window near an extreme center `w` of the box of
three centers, it vanishes with the last window near every point outside of the box. -/
theorem exterior_center (hS : Positive S) (hl : Lone S) {c d y z w : Space}
    (hw : ∃ i, (c i ≤ w i ∧ d i ≤ w i ∧ y i ≤ w i) ∨ (w i ≤ c i ∧ w i ≤ d i ∧ w i ≤ y i))
    (hz : ∃ i, Beyond (z i) (c i) (d i) (y i)) {r₀ : ℝ} (h0 : 0 < r₀) :
    ∃ r > 0, r ≤ r₀ ∧ ∀ p q h, Smooth p → Smooth q → Window h → tsupport p ⊆ ball c r →
      tsupport q ⊆ ball d r → (∀ x, h x ≠ 0 → x ∈ ball y r) → Null (S (Δ p) (Δ q) h) w r₀ →
      Null (S (Δ p) (Δ q) h) z r := by
  let m : Fin 3 → ℝ := fun l => min (c l) (min (d l) (y l))
  let M : Fin 3 → ℝ := fun l => max (c l) (max (d l) (y l))
  obtain ⟨g,hg,j,hj⟩ : ∃ g > 0, ∃ j, M j + g ≤ z j ∨ z j ≤ m j - g := by
    obtain ⟨j,⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩⟩ := hz
    · have : M j < z j := max_lt h1 (max_lt h2 h3)
      exact ⟨z j - M j,by linarith,j,.inl (by linarith)⟩
    · have : z j < m j := lt_min h1 (lt_min h2 h3)
      exact ⟨m j - z j,by linarith,j,.inr (by linarith)⟩
  have hr : 0 < min (r₀/4) (g/3) := by positivity
  set r := min (r₀/4) (g/3)
  have r1 : r ≤ r₀/4 := min_le_left _ _
  have r2 : r ≤ g/3 := min_le_right _ _
  have cm (l : Fin 3) : m l ≤ c l ∧ m l ≤ d l ∧ m l ≤ y l :=
    ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have cM (l : Fin 3) : c l ≤ M l ∧ d l ≤ M l ∧ y l ≤ M l :=
    ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hb (a : Space) (ha : ∀ l, m l ≤ a l ∧ a l ≤ M l) :
      ball a r ⊆ box (fun l => m l - r) fun l => M l + r := fun x hx l => by
    have := abs_le.mp (coordinate_ball hx l)
    constructor <;> linarith [ha l]
  obtain ⟨a,ha,had⟩ : ∃ a ∈ exterior (fun l => m l - r) fun l => M l + r, dist a w = 2*r := by
    have hn (t : ℝ) (i : Fin 3) : dist (w + t • axis i) w = |t| := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul]; simp [axis]
    have he (t : ℝ) (i : Fin 3) : (w + t • axis i) i = w i + t := by simp [axis]
    obtain ⟨i,⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩⟩ := hw
    · refine ⟨w + (2*r) • axis i,⟨i,.inl ?_⟩,by rw [hn,abs_of_pos (by linarith)]⟩
      have : M i ≤ w i := max_le h1 (max_le h2 h3)
      rw [he]; linarith
    · refine ⟨w + (-(2*r)) • axis i,⟨i,.inr ?_⟩,by rw [hn,abs_neg,abs_of_pos (by linarith)]⟩
      have : w i ≤ m i := le_min h1 (le_min h2 h3)
      rw [he]; linarith
  refine ⟨r,hr,by linarith,fun p q h hp hq hh bp bq bh hn k hk hs => ?_⟩
  refine exterior_propagate hS hl hp hq hh (bp.trans (hb c fun l => ⟨(cm l).1,(cM l).1⟩))
    (bq.trans (hb d fun l => ⟨(cm l).2.1,(cM l).2.1⟩))
    (fun x hx => hb y (fun l => ⟨(cm l).2.2,(cM l).2.2⟩) (bh x hx)) ha (δ := r₀ - 2*r)
    (by linarith) (fun f hf hs => hn f hf (hs.trans (ball_subset_ball' (by rw [had]; linarith))))
    hk fun x hx => ⟨j,?_⟩
  have h1 := abs_le.mp (coordinate_ball (hs hx) j)
  rcases hj with hj | hj
  · left; linarith
  · right; linarith

/-- The vanishing with a last window outside of the box of the other three centers. -/
theorem local_exterior (hS : Positive S) (hl : Lone S) {c d y z : Space} (hcd : c ≠ d)
    (hy : ∃ i, Beyond (y i) (c i) (d i) (c i)) (hz : ∃ i, Beyond (z i) (c i) (d i) (y i)) :
    ∃ r > 0, ∀ p q h k, Smooth p → Smooth q → Window h → Smooth k → tsupport p ⊆ ball c r →
      tsupport q ⊆ ball d r → (∀ x, h x ≠ 0 → x ∈ ball y r) → tsupport k ⊆ ball z r →
      S (Δ p) (Δ q) h k = 0 := by
  have hs : Extreme c d y y ∨ Extreme d c y y := by
    obtain ⟨j,hj⟩ : ∃ j, c j ≠ d j := by
      by_contra h
      push Not at h
      exact hcd (PiLp.ext h)
    rcases lt_or_gt_of_ne hj with h | h
    · rcases lt_or_ge (c j) (y j) with h1 | h1
      · exact .inl (extreme_of_beyond ⟨j,.inr ⟨h,h1,h1⟩⟩)
      · exact .inr (extreme_of_beyond ⟨j,.inl ⟨h,by linarith,by linarith⟩⟩)
    · rcases lt_or_ge (d j) (y j) with h1 | h1
      · exact .inr (extreme_of_beyond ⟨j,.inr ⟨h,h1,h1⟩⟩)
      · exact .inl (extreme_of_beyond ⟨j,.inl ⟨h,by linarith,by linarith⟩⟩)
  obtain ⟨r₀,h0,H⟩ : ∃ r > 0, ∀ p q h k, Smooth p → Smooth q → Window h → Window k →
      tsupport p ⊆ ball c r → tsupport q ⊆ ball d r → (∀ x, h x ≠ 0 → x ∈ ball y r) →
      (∀ x, k x ≠ 0 → x ∈ ball y r) → S (Δ p) (Δ q) h k = 0 := by
    rcases hs with hs | hs
    · obtain ⟨r,hr,H⟩ := lone_center hl hs
      exact ⟨r,hr,fun p q h k sp sq wh wk bp bq bh bk =>
        (H p q h k sp sq wh wk bp bq bh bk).1⟩
    · obtain ⟨r,hr,H⟩ := lone_center hl hs
      exact ⟨r,hr,fun p q h k sp sq wh wk bp bq bh bk =>
        (hS.swap _ _ _ _).trans (H q p h k sq sp wh wk bq bp bh bk).1⟩
  obtain ⟨r,hr,hrr,h⟩ := exterior_center hS hl (c := c) (d := d) (y := y) (w := y)
    (hy.imp fun i h => h.imp (fun h => ⟨h.1.le,h.2.1.le,le_rfl⟩) fun h => ⟨h.1.le,h.2.1.le,le_rfl⟩)
    hz h0
  have hb (a : Space) : ball a r ⊆ ball a r₀ := ball_subset_ball hrr
  exact ⟨r,hr,fun p q u k sp sq wu sk bp bq bu bk => h p q u sp sq wu bp bq bu
    (fun f hf hs => H p q u f sp sq wu hf.window (bp.trans (hb _)) (bq.trans (hb _))
      (fun x hx => hb _ (bu x hx)) fun x hx => hs (subset_tsupport f hx)) k sk bk⟩

/-- A point outside of the unit ball is outside of the box of two points near the origin. -/
theorem outside {c d y : Space} (hc : ‖c‖ ≤ 1/8) (hd : ‖d‖ ≤ 1/8) (hy : 1 ≤ ‖y‖) :
    ∃ i, Beyond (y i) (c i) (d i) (c i) := by
  have hi : ∃ i, 1/2 ≤ |y i| := by
    by_contra h
    push Not at h
    have hs := EuclideanSpace.real_norm_sq_eq y
    rw [Fin.sum_univ_three] at hs
    have e (i : Fin 3) : (y i)^2 ≤ 1/4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (y i),h i]
    nlinarith [e 0,e 1,e 2]
  obtain ⟨i,hi⟩ := hi
  have h1 := abs_le.mp ((show |c i| ≤ ‖c‖ by simpa using PiLp.norm_apply_le c i).trans hc)
  have h2 := abs_le.mp ((show |d i| ≤ ‖d‖ by simpa using PiLp.norm_apply_le d i).trans hd)
  refine ⟨i,(le_abs'.mp hi).symm.imp (fun h => ?_) fun h => ?_⟩
  · exact ⟨by linarith,by linarith,by linarith⟩
  · exact ⟨by linarith,by linarith,by linarith⟩

theorem near_support {f : Space → ℝ} (h : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/8) {x : Space}
    (hx : x ∈ tsupport f) : ‖x‖ ≤ 1/8 :=
  closure_minimal (s := Function.support f) (t := {x | ‖x‖ ≤ 1/8}) h
    (isClosed_le continuous_norm continuous_const) hx

theorem far_support {f : Space → ℝ} (h : ∀ x, f x ≠ 0 → 1 ≤ ‖x‖) {x : Space}
    (hx : x ∈ tsupport f) : 1 ≤ ‖x‖ :=
  closure_minimal (s := Function.support f) (t := {x | 1 ≤ ‖x‖}) h
    (isClosed_le continuous_const continuous_norm) hx

theorem Piece.mem {c : Space} {r : ℝ} {f : Space → ℝ} (h : Piece p c r f) (x : Space)
    (hx : f x ≠ 0) : x ∈ Metric.ball c r := h.ball (subset_tsupport f hx)

/-- The Laplacians of a pair near the origin with separated supports do not interact. -/
theorem local_of_positive (hS : Positive S) (hl : Lone S) : Local S := by
  intro p q h k sp sq sh sk bp bq hd bh bk
  refine glue_four (T := fun p q h k => S (Δ p) (Δ q) h k)
    (fun q h k _ _ _ I F hF => ?_) (fun p h k _ _ _ I F hF => ?_)
    (fun p q k _ _ _ I F hF => ?_) (fun p q h _ _ _ I F hF => ?_) sp sq sh sk
    fun c hc d hd' y hy z hz => ?_
  · dsimp only
    rw [laplace_sum I fun i hi => (hF i hi).smooth]
    simp only [map_sum,LinearMap.sum_apply]
  · dsimp only
    rw [laplace_sum I fun i hi => (hF i hi).smooth]
    simp only [map_sum,LinearMap.sum_apply]
  · simp only [map_sum,LinearMap.sum_apply]
  · simp only [map_sum]
  have hcd : c ≠ d := fun h => Set.disjoint_left.mp hd hc (h ▸ hd')
  have oy := outside (near_support bp hc) (near_support bq hd') (far_support bh hy)
  have oz := outside (near_support bp hc) (near_support bq hd') (far_support bk hz)
  rcases position (z := z) hcd oy with he | he | he | he
  · obtain ⟨r,hr,H⟩ := lone_center hl he
    exact ⟨r,hr,fun p q h k hp hq hh hk => (H p q h k hp.smooth hq.smooth hh.smooth.window
      hk.smooth.window hp.ball hq.ball hh.mem hk.mem).1⟩
  · obtain ⟨r,hr,H⟩ := lone_center hl he
    exact ⟨r,hr,fun p q h k hp hq hh hk => (hS.swap _ _ _ _).trans
      (H q p h k hq.smooth hp.smooth hh.smooth.window hk.smooth.window hq.ball hp.ball
        hh.mem hk.mem).1⟩
  · obtain ⟨r,hr,H⟩ := local_exterior hS hl hcd oy he
    exact ⟨r,hr,fun p q h k hp hq hh hk => H p q h k hp.smooth hq.smooth hh.smooth.window
      hk.smooth hp.ball hq.ball hh.mem hk.ball⟩
  · obtain ⟨r,hr,H⟩ := local_exterior hS hl hcd oz he
    exact ⟨r,hr,fun p q h k hp hq hh hk => (hS.swap_right _ _ _ _).trans
      (H p q k h hp.smooth hq.smooth hk.smooth.window hh.smooth hp.ball hq.ball hk.mem hh.ball)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
