module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Bound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Clipping every coordinate to `[η, 1-η]` makes a function with continuous
partial derivatives constant near each pair of opposite faces. Its increments
are then dominated by a multiple of those of `T`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open Filter MeasureTheory
open scoped Classical Topology unitInterval

variable {V : Type} [Fintype V] {W T : (V → ℝ) → ℝ} {v D S : V → (V → ℝ) → ℝ} {c : V → ℝ}
  {F : (V → ℝ) → ℝ} {G : V → (V → ℝ) → ℝ} {η : ℝ}

/-- Clip one coordinate. -/
def clip (η x : ℝ) : ℝ := max η (min x (1 - η))

/-- Clip all coordinates. -/
def clipAll (η : ℝ) (t : V → ℝ) (i : V) : ℝ := clip η (t i)

theorem clip_mono (η : ℝ) : Monotone (clip η) :=
  fun _ _ h => max_le_max le_rfl (min_le_min_right _ h)

theorem clip_mem (h1 : η ≤ 1 / 2) (x : ℝ) : clip η x ∈ Set.Icc η (1 - η) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clip_sub_le {x y : ℝ} (h : x ≤ y) : clip η y - clip η x ≤ y - x := by
  have h1 := abs_max_sub_max_le_abs (min y (1 - η)) (min x (1 - η)) η
  have h2 := abs_min_sub_min_le_max y (1 - η) x (1 - η)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg (sub_nonneg.mpr h)] at h2
  rw [max_comm _ η, max_comm _ η] at h1
  exact (le_abs_self _).trans (h1.trans h2)

omit [Fintype V] in
theorem clipAll_cube (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) (t : V → ℝ) :
    clipAll η t ∈ Set.Icc (0 : V → ℝ) 1 :=
  ⟨fun i => h0.trans (clip_mem h1 (t i)).1, fun i => (clip_mem h1 (t i)).2.trans
    (by simpa using h0)⟩

omit [Fintype V] in
theorem clipAll_update (η : ℝ) (t : V → ℝ) (i : V) (r : ℝ) :
    clipAll η (Function.update t i r) = Function.update (clipAll η t) i (clip η r) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [clipAll]
  · simp [clipAll, hj]

omit [Fintype V] in
theorem continuous_clipAll (η : ℝ) : Continuous (clipAll (V := V) η) :=
  continuous_pi fun i => continuous_const.max ((continuous_apply i).min continuous_const)

omit [Fintype V] in
theorem update_cube {t : V → ℝ} (ht : t ∈ Set.Icc (0 : V → ℝ) 1) (i : V) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : Function.update t i r ∈ Set.Icc (0 : V → ℝ) 1 := by
  constructor <;> intro j <;> by_cases hj : j = i
  · subst hj; simpa using hr.1
  · simpa [hj] using ht.1 j
  · subst hj; simpa using hr.2
  · simpa [hj] using ht.2 j

/-- Monotonicity on the cube may be checked in one coordinate at a time. -/
theorem le_of_coordinates {Φ : (V → ℝ) → ℝ}
    (h : ∀ i, ∀ t ∈ Set.Icc (0 : V → ℝ) 1, ∀ r, t i ≤ r → r ≤ 1 → Φ t ≤ Φ (Function.update t i r))
    {s t : V → ℝ} (hs : s ∈ Set.Icc (0 : V → ℝ) 1) (ht : t ∈ Set.Icc (0 : V → ℝ) 1)
    (hst : s ≤ t) : Φ s ≤ Φ t := by
  have key (A : Finset V) : (A.piecewise t s ∈ Set.Icc (0 : V → ℝ) 1) ∧
      Φ s ≤ Φ (A.piecewise t s) := by
    induction A using Finset.induction_on with
    | empty => simpa using hs
    | insert i A hi ih =>
      rw [Finset.piecewise_insert]
      refine ⟨update_cube ih.1 i ⟨ht.1 i, ht.2 i⟩, ih.2.trans (h i _ ih.1 _ ?_ (ht.2 i))⟩
      simpa [hi] using hst i
  simpa using (key Finset.univ).2

omit [Fintype V] in
theorem HasPartial.sub_le {Φ E : (V → ℝ) → ℝ} {i : V} (h : HasPartial Φ E i) (t : V → ℝ)
    {a b M : ℝ} (hab : a ≤ b) (hM : ∀ r ∈ Set.Icc a b, |E (Function.update t i r)| ≤ M) :
    |Φ (Function.update t i b) - Φ (Function.update t i a)| ≤ M * (b - a) := by
  have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => Φ (Function.update t i r)) (fun r _ => (h.at t r).hasDerivWithinAt)
    (fun r hr => hM r hr) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h1

omit [Fintype V] in
theorem HasPartial.le_sub {Φ E : (V → ℝ) → ℝ} {i : V} (h : HasPartial Φ E i) (t : V → ℝ)
    {a b m : ℝ} (hab : a ≤ b) (hm : ∀ r ∈ Set.Icc a b, m ≤ E (Function.update t i r)) :
    m * (b - a) ≤ Φ (Function.update t i b) - Φ (Function.update t i a) := by
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (f := fun r => Φ (Function.update t i r))
    (fun r _ => (h.at t r).continuousAt.continuousWithinAt)
    (fun r _ => (h.at t r).differentiableAt.differentiableWithinAt) (fun r hr => ?_)
    a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab) hab
  rw [(h.at t r).deriv]
  exact hm r (interior_subset hr)

/-- A positive lower bound for `v i` away from the two faces. -/
theorem Drift.exists_inner (h : Drift W T v D S c) (h0 : 0 < η) (h1 : η ≤ 1 / 2) (i : V) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Icc (0 : V → ℝ) 1, t i ∈ Set.Icc η (1 - η) → m ≤ v i t := by
  let A : Set (V → ℝ) := Set.Icc (0 : V → ℝ) 1 ∩ {t | t i ∈ Set.Icc η (1 - η)}
  have hA : IsCompact A := isCompact_Icc.inter_right
    (isClosed_Icc.preimage (continuous_apply i))
  have hne : A.Nonempty := ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, fun _ => by norm_num⟩,
    ⟨h1, by linarith⟩⟩
  obtain ⟨t, ht, hm⟩ := hA.exists_isMinOn hne (h.contv i).continuousOn
  exact ⟨v i t, h.inner i t ht.1 (h0.trans_le ht.2.1) (ht.2.2.trans_lt (by linarith)),
    fun s hs hs' => hm ⟨hs, hs'⟩⟩

theorem Drift.clip_increment (h : Drift W T v D S c) (h0 : 0 < η) (h1 : η ≤ 1 / 2) (i : V)
    {m : ℝ}
    (hm : ∀ t ∈ Set.Icc (0 : V → ℝ) 1, t i ∈ Set.Icc η (1 - η) → m ≤ v i t)
    {t : V → ℝ} (ht : t ∈ Set.Icc (0 : V → ℝ) 1) {r : ℝ} (hr : t i ≤ r) (hr1 : r ≤ 1) :
    m / c i * (clip η r - clip η (t i)) ≤ T (Function.update t i r) - T t := by
  have hc := h.pos i
  have hS {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ S i (Function.update t i x) := by
    have hcube := update_cube ht i hx
    have := (h.nonneg i _ hcube).trans (h.bound i _ hcube)
    exact nonneg_of_mul_nonneg_right this hc
  have hmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      T (Function.update t i a) ≤ T (Function.update t i b) := by
    have := (h.slope i).le_sub t hab (m := 0) fun x hx => hS ⟨ha.trans hx.1, hx.2.trans hb⟩
    linarith
  have ht0 : 0 ≤ t i := ht.1 i
  rcases (clip_mono η hr).eq_or_lt with he | hlt
  · rw [he, sub_self, mul_zero, sub_nonneg]
    simpa using hmono ht0 hr hr1
  have ha : t i ≤ clip η (t i) := by
    by_contra! hn
    have h2 : 1 - η < t i := by
      by_contra! h3
      rw [clip, min_eq_left h3] at hn
      exact (le_max_right _ _).not_gt hn
    rw [clip, clip, min_eq_right h2.le, min_eq_right (h2.le.trans hr)] at hlt
    exact lt_irrefl _ hlt
  have hb : clip η r ≤ r := by
    by_contra! hn
    have h2 : r < η := by
      by_contra! h3
      rw [clip] at hn
      exact (max_le h3 (min_le_left _ _)).not_gt hn
    have e (x : ℝ) (hx : x < η) : clip η x = η :=
      max_eq_left ((min_le_left _ _).trans hx.le)
    rw [e r h2, e _ (hr.trans_lt h2)] at hlt
    exact lt_irrefl _ hlt
  have hca := clip_mem h1 (t i)
  have hcb := clip_mem h1 r
  have h2 := (h.slope i).le_sub t hlt.le (m := m / c i) fun x hx => by
    have hx' : x ∈ Set.Icc η (1 - η) := ⟨hca.1.trans hx.1, hx.2.trans hcb.2⟩
    have hcube := update_cube ht i (r := x) ⟨h0.le.trans hx'.1, hx'.2.trans (by linarith)⟩
    rw [div_le_iff₀' hc]
    exact (hm _ hcube (by simpa using hx')).trans (h.bound i _ hcube)
  have h3 := hmono ht0 ha (hca.2.trans (by linarith))
  have h4 := hmono (h0.le.trans hcb.1) hb hr1
  rw [Function.update_eq_self] at h3
  linarith

/-- The clipped function satisfies the hypotheses of the bound on the cube. -/
theorem Drift.tame_clip (h : Drift W T v D S c) (h0 : 0 < η) (h1 : η ≤ 1 / 2)
    (hF : Continuous F) (hG : ∀ i, Continuous (G i)) (hd : ∀ i, HasPartial F (G i) i) :
    ∃ K : ℝ, Tame T (F ∘ clipAll η) (fun i t => G i (clipAll η t) ^ 2) K := by
  choose m hm0 hm using h.exists_inner h0 h1
  choose M hM hM' using fun i => exists_grid_bound (hG i)
  have hnn (i : V) : 0 ≤ M i * c i / m i :=
    div_nonneg (mul_nonneg (hM i) (h.pos i).le) (hm0 i).le
  refine ⟨∑ i, M i * c i / m i, hF.comp (continuous_clipAll η),
    fun i => ((hG i).comp (continuous_clipAll η)).pow 2, Finset.sum_nonneg fun i _ => hnn i,
    fun _ _ => sq_nonneg _, fun s hs t ht hst => ?_, fun i ε hε => ?_⟩
  · have step (i : V) (t : V → ℝ) (ht : t ∈ Set.Icc (0 : V → ℝ) 1) (r : ℝ) (hr : t i ≤ r)
        (hr1 : r ≤ 1) : |F (clipAll η (Function.update t i r)) - F (clipAll η t)| ≤
          (∑ i, M i * c i / m i) * (T (Function.update t i r) - T t) := by
      have h2 := h.clip_increment h0 h1 i (hm i) ht hr hr1
      have h3 := (hd i).sub_le (clipAll η t) (clip_mono η hr) (M := M i) fun x hx =>
        hM' i _ (update_cube (clipAll_cube h0.le h1 t) i
          ⟨h0.le.trans ((clip_mem h1 _).1.trans hx.1),
            hx.2.trans ((clip_mem h1 _).2.trans (by linarith))⟩)
      rw [show Function.update (clipAll η t) i (clip η (t i)) = clipAll η t from
        Function.update_eq_self i _] at h3
      rw [clipAll_update]
      refine h3.trans ?_
      have h4 := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      have hq : 0 ≤ clip η r - clip η (t i) := sub_nonneg.mpr (clip_mono η hr)
      have h5 : M i * (clip η r - clip η (t i)) =
          M i * c i / m i * (m i / c i * (clip η r - clip η (t i))) := by
        have := (h.pos i).ne'
        have := (hm0 i).ne'
        field_simp
      rw [h5]
      exact mul_le_mul h4 h2 (mul_nonneg (div_pos (hm0 i) (h.pos i)).le hq)
        (Finset.sum_nonneg fun j _ => hnn j)
    let K := ∑ i, M i * c i / m i
    have hp := le_of_coordinates (Φ := fun t => K * T t + F (clipAll η t))
      (fun i t ht r hr hr1 => by
        have := (abs_le.mp (step i t ht r hr hr1)).1
        change K * T t + _ ≤ K * T _ + _
        linarith) hs ht hst
    have hn := le_of_coordinates (Φ := fun t => K * T t - F (clipAll η t))
      (fun i t ht r hr hr1 => by
        have := (abs_le.mp (step i t ht r hr hr1)).2
        change K * T t - _ ≤ K * T _ - _
        linarith) hs ht hst
    rw [abs_le]
    constructor <;> dsimp only [Function.comp_apply, K] at hp hn ⊢ <;> linarith
  · have hK : IsCompact (Set.Icc (0 : V → ℝ) 1) := isCompact_Icc
    obtain ⟨δ, hδ, hdel⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous ((hG i).pow 2).continuousOn) ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hn u
    have hn0 : 0 < (n + 1 : ℝ) := by positivity
    by_cases hu : IsMax (u i)
    · rw [up_of_isMax hu, sub_self, sq (0 : ℝ), mul_zero, mul_zero]
      positivity
    let a := point n u i
    let b := a + 1 / (n + 1 : ℝ)
    have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
    let p := clipAll η (point n u)
    have hp := clipAll_cube h0.le h1 (point n u)
    have hstep := clip_sub_le (η := η) hab
    have hba : b - a = 1 / (n + 1 : ℝ) := add_sub_cancel_left _ _
    rw [hba] at hstep
    have h2 := (hd i).sub_le p (clip_mono η hab) (M := Real.sqrt (G i p ^ 2 + ε)) fun x hx => by
      have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le.trans ((clip_mem h1 _).1.trans hx.1),
        hx.2.trans ((clip_mem h1 _).2.trans (by linarith))⟩
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      have h3 := hdel _ (update_cube hp i hx1) _ hp (lt_of_le_of_lt
        ((dist_pi_le_iff (by positivity)).mpr fun j => ?_) hn)
      · rw [Real.dist_eq] at h3
        have := (abs_lt.mp h3).2
        simp only [Pi.pow_apply] at this
        linarith
      · by_cases hj : j = i
        · subst hj
          have h4 : clipAll η (point n u) j = clip η a := rfl
          rw [Function.update_self, Real.dist_eq, h4, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          exact (sub_le_sub_right hx.2 _).trans hstep
        · rw [Function.update_of_ne hj, dist_self]
          positivity
    rw [show Function.update p i (clip η a) = p from Function.update_eq_self i _] at h2
    have h4 : F (clipAll η (point n (up i u))) = F (Function.update p i (clip η b)) := by
      rw [point_up n hu, clipAll_update]
    simp only [Function.comp_apply]
    rw [h4]
    have h5 := h2.trans (mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _))
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h6
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
    field_simp
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
