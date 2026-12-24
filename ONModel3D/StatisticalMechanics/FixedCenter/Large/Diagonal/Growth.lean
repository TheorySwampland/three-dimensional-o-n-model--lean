module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Local
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Strict
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The second moment at a site changes by a bounded factor when the radii at
the site and its neighbours are reduced, and the lower bound of the quadratic
form follows at the original radii, uniform-phase-diagram/arm/diagonal.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {g : V}

/-- All moves across the edges at `x` for a charge. -/
def activity (B : V → V → ℝ) (R : V → ℝ) (x : V) (r : V → ℤ) : ℝ :=
  ∑ w, joint B R x w * (1 / 2 * (corr B R (r + hop x w) + corr B R (r + hop w x)))

/-- A bound of the moves at one site controls the dependence on its radius. -/
theorem value_le_exp (hB : Coupling B) {r : V → ℤ} {R : V → ℝ} (hR : R ∈ box V) {x : V}
    {ρ a : ℝ} (hρ : 1 / 4 ≤ ρ) (hρx : ρ ≤ R x) (ha : 0 ≤ a)
    (h : ∀ s, ρ ≤ s → s ≤ R x →
      activity B (update R x s) x r ≤ a * corr B (update R x s) r) :
    value B r R ≤ Real.exp (4 * a) * value B r (update R x ρ) := by
  let f (t : ℝ) : ℝ := value B r (update R x t)
  let f' (s : ℝ) : ℝ := ∑ y, B x y * R y * (1 / 2 * (value B (r + hop x y) (update R x s) +
    value B (r + hop y x) (update R x s)))
  have hf (s : ℝ) : HasDerivAt f (f' s) s := hasDerivAt_value hB r R x s
  have hb (s : ℝ) (h0 : ρ ≤ s) (h1 : s ≤ R x) : ∀ y, 0 ≤ update R x s y := fun y =>
    (update_box hR x ⟨by linarith only [hρ, h0], h1.trans (hR x).2⟩ y).1
  have h1 (s : ℝ) (h0 : ρ ≤ s) (h1 : s ≤ R x) : f' s ≤ 4 * a * f s := by
    let Q := update R x s
    have hz := value_zero_pos B Q
    have h2 : s * f' s = value B 0 Q * activity B Q x r := by
      rw [activity, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [value_eq_corr (r + hop x y), value_eq_corr (r + hop y x), joint]
      by_cases hy : y = x
      · subst hy
        rw [hB.loop]
        ring
      · rw [show Q x = s from update_self _ _ _, show Q y = R y from update_of_ne hy _ _]
        ring
    have h3 : s * f' s ≤ a * f s := by
      rw [h2]
      change _ ≤ a * value B r Q
      rw [value_eq_corr r, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h s h0 h1) hz.le
    have h4 : 0 ≤ f s := value_nonneg hB r (hb s h0 h1)
    have hs : 1 / 4 ≤ s := hρ.trans h0
    have h5 : 0 ≤ f' s := by
      by_contra hn
      have h6 : 0 ≤ s * f' s := by
        rw [h2]
        exact mul_nonneg hz.le (Finset.sum_nonneg fun w _ => mul_nonneg
          (joint_nonneg hB (hb s h0 h1) x w) (mul_nonneg (by norm_num)
            (add_nonneg (corr_nonneg hB (hb s h0 h1) _) (corr_nonneg hB (hb s h0 h1) _))))
      nlinarith only [hn, h6, hs]
    nlinarith only [h3, h5, hs, mul_nonneg ha h4]
  let G (t : ℝ) : ℝ := Real.exp (-(4 * a) * t) * f t
  have hG (s : ℝ) : HasDerivAt G (Real.exp (-(4 * a) * s) * (f' s - 4 * a * f s)) s := by
    have h2 : HasDerivAt (fun t => -(4 * a) * t) (-(4 * a)) s := by
      simpa using (hasDerivAt_id' s).const_mul (-(4 * a))
    refine (h2.exp.mul (hf s)).congr_deriv ?_
    ring
  have h2 : AntitoneOn G (Set.Icc ρ (R x)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s _ => (hG s).continuousAt.continuousWithinAt)
      (fun s _ => (hG s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hG s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (h1 s hs.1.le hs.2.le))
  have h3 : G (R x) ≤ G ρ := h2 ⟨le_rfl, hρx⟩ ⟨hρx, le_rfl⟩ hρx
  have h4 : 0 ≤ f ρ := value_nonneg hB r (hb ρ le_rfl hρx)
  have h5 : f (R x) = value B r R := by
    change value B r (update R x (R x)) = _
    rw [update_eq_self]
  rw [← h5]
  have h6 : f (R x) = Real.exp (4 * a * R x) * G (R x) := by
    change _ = Real.exp (4 * a * R x) * (Real.exp (-(4 * a) * R x) * f (R x))
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h6]
  refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
  change Real.exp (4 * a * R x) * (Real.exp (-(4 * a) * ρ) * f ρ) ≤ Real.exp (4 * a) * f ρ
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) h4
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr (hR x).2), mul_nonneg ha
    ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hρ)]

/-- A site and its neighbours. -/
def ball (B : V → V → ℝ) (g i : V) : Finset V := insert i (near B g i)

theorem low_mem (i x : V) : low B g i x ∈ Set.Icc (1 / 4 : ℝ) 1 := by
  rw [low]
  by_cases hx : x ∈ near B g i
  · rw [Finset.piecewise_eq_of_mem _ _ _ hx]
    exact ⟨by norm_num, by norm_num⟩
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hx]
    by_cases h : x = i
    · subst h
      rw [update_self]
      exact ⟨le_rfl, by norm_num⟩
    · rw [update_of_ne h]
      exact ⟨by norm_num, le_rfl⟩

/-- Reduce all radii in the ball. -/
theorem value_low (hB : Coupling B) (i : V) {r : V → ℤ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ R ∈ box V, (∀ z ∈ ball B g i, 1 / 4 ≤ R z) → ∀ x ∈ ball B g i,
      activity B R x r ≤ a * corr B R r) :
    value B r 1 ≤ Real.exp (4 * a) ^ (ball B g i).card * value B r (low B g i) := by
  have hq (T : Finset V) (x : V) :
      (T.piecewise (low B g i) 1 : V → ℝ) x ∈ Set.Icc (1 / 4 : ℝ) 1 := by
    by_cases hx : x ∈ T
    · rw [Finset.piecewise_eq_of_mem _ _ _ hx]
      exact low_mem i x
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hx]
      exact ⟨by norm_num, le_rfl⟩
  have h1 (T : Finset V) (hT : T ⊆ ball B g i) :
      value B r 1 ≤ Real.exp (4 * a) ^ T.card * value B r (T.piecewise (low B g i) 1) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert x T hx ih =>
      let R : V → ℝ := T.piecewise (low B g i) 1
      have hRb : R ∈ box V := fun y => ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans (hq T y).1, (hq T y).2⟩
      have hRx : R x = 1 := Finset.piecewise_eq_of_notMem _ _ _ hx
      have h2 := value_le_exp hB (r := r) hRb (x := x) (ρ := low B g i x) (low_mem i x).1
        (by rw [hRx]; exact (low_mem i x).2) ha fun s hs hs' =>
          h _ (update_box hRb x ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans ((low_mem i x).1.trans hs),
            hs'.trans (hRb x).2⟩) (fun z _ => by
              by_cases hz : z = x
              · subst hz
                rw [update_self]
                exact (low_mem i z).1.trans hs
              · rw [update_of_ne hz]
                exact (hq T z).1) x (hT (Finset.mem_insert_self _ _))
      rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hx, pow_succ, mul_assoc]
      exact (ih fun y hy => hT (Finset.mem_insert_of_mem hy)).trans
        (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h2 : ((ball B g i).piecewise (low B g i) 1 : V → ℝ) = low B g i := by
    funext x
    by_cases hx : x ∈ ball B g i
    · exact Finset.piecewise_eq_of_mem _ _ _ hx
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hx]
      rw [ball, Finset.mem_insert, not_or] at hx
      rw [low, Finset.piecewise_eq_of_notMem _ _ _ hx.2, update_of_ne hx.1]
  have h3 := h1 _ subset_rfl
  rwa [h2] at h3

omit [DecidableEq V] in
theorem value_neg (r : V → ℤ) (R : V → ℝ) : value B (-r) R = value B r R := by
  rw [value_eq_corr (-r), value_eq_corr r, corr_neg]

/-- The constant of the lower bound. -/
def floor (d : ℕ) (k K S : ℝ) : ℝ :=
  gain d (min k 1) K * (Real.exp (4 * (drift S (k / 16) + S)) ^ (d + 1))⁻¹

theorem floor_pos {d : ℕ} {k K S : ℝ} (hk : 0 < k) (hK : 0 ≤ K) : 0 < floor d k K S :=
  mul_pos (gain_pos (lt_min hk one_pos) hK) (inv_pos.mpr (pow_pos (Real.exp_pos _) _))

/-- The local lower bound of the quadratic form of a circle system. -/
theorem square_lower (hB : Coupling B) {A : Finset V} {d : ℕ} {k K S : ℝ}
    (hA : Sparse B g A d K) (hg : g ∉ A) (hK : 0 ≤ K) (hk : 0 < k) (hS0 : 0 ≤ S)
    (hlow : ∀ i ∈ A, ∀ y ∈ near B g i, k ≤ B i y)
    (hS : ∀ i ∈ A, ∀ z ∈ ball B g i, ∑ w, B z w ≤ S) (w : V → ℝ) :
    floor d k K S * ∑ i ∈ A, w i ^ 2 * (value B 0 1 * value B (twice g i) 1) ≤
      square B g w g 0 1 := by
  have h1 := square_ge hB hA hg hK (lt_min hk one_pos) (min_le_right k 1)
    (fun i hi y hy => (min_le_left k 1).trans (hlow i hi y hy)) w
  refine le_trans ?_ h1
  rw [floor, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (gain_pos (lt_min hk one_pos) hK).le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hne : i ≠ g := fun h => hg (h ▸ hi)
  have hj {R : V → ℝ} (hR : R ∈ box V) (z : V) (hz : z ∈ ball B g i) :
      ∑ w, joint B R z w ≤ S := by
    refine (Finset.sum_le_sum fun w _ => ?_).trans (hS i hi z hz)
    refine mul_le_of_le_one_right (hB.nonneg z w) ?_
    exact (mul_le_mul (hR z).2 (hR w).2 (hR w).1 zero_le_one).trans_eq (one_mul 1)
  have hd : 0 ≤ drift S (k / 16) := drift_nonneg hS0 (by positivity)
  have h2 := value_low (g := g) hB i (r := twice g i) hd fun R hR hz x hx => by
    refine moves_le hB (fun y => (hR y).1) hne (by positivity) hS0
      (hj hR i (Finset.mem_insert_self _ _)) ?_
    rcases Finset.mem_insert.mp hx with h | h
    · exact Or.inl h
    · have h' := Finset.mem_filter.mp h
      refine Or.inr ⟨fun h0 => self_not_near hB i (h0 ▸ h), h'.2.1, ?_, hj hR x hx⟩
      have h3 : (1 / 4 : ℝ) * (1 / 4) ≤ R i * R x :=
        mul_le_mul (hz i (Finset.mem_insert_self _ _)) (hz x hx) (by norm_num) (hR i).1
      have h4 := mul_le_mul (hlow i hi x h) h3 (by norm_num) (hB.nonneg i x)
      refine le_trans (le_of_eq ?_) h4
      ring
  have h3 := value_low (g := g) hB i (r := 0) hS0 fun R hR _ x hx => by
    rw [corr_zero, mul_one]
    refine (Finset.sum_le_sum fun w _ => ?_).trans (hj hR x hx)
    refine mul_le_of_le_one_right (joint_nonneg hB (fun y => (hR y).1) x w) ?_
    linarith only [corr_le_one (B := B) (R := R) (0 + hop x w),
      corr_le_one (B := B) (R := R) (0 + hop w x)]
  have hcard : (ball B g i).card ≤ d + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hA.degree i hi))
  have hv : value B (hop i g + hop i g) (low B g i) = value B (twice g i) (low B g i) := by
    rw [← value_neg]
    congr 1
    unfold twice hop one
    abel
  have hb0 (x : V) : 0 ≤ low B g i x := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (low_mem i x).1
  have hp0 := value_nonneg hB 0 hb0
  have hp1 := value_nonneg hB (twice g i) hb0
  have hq0 := value_nonneg hB (twice g i) (R := 1) fun _ => zero_le_one
  let E := Real.exp (4 * (drift S (k / 16) + S))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have h4 := mul_le_mul h3 h2 hq0 (mul_nonneg (by positivity) hp0)
  have h5 : Real.exp (4 * S) ^ (ball B g i).card * value B 0 (low B g i) *
      (Real.exp (4 * drift S (k / 16)) ^ (ball B g i).card * value B (twice g i) (low B g i)) =
        E ^ (ball B g i).card * (value B 0 (low B g i) * value B (twice g i) (low B g i)) := by
    have h6 : E = Real.exp (4 * S) * Real.exp (4 * drift S (k / 16)) := by
      change Real.exp (4 * (drift S (k / 16) + S)) = _
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h6, mul_pow]
    ring
  rw [h5] at h4
  have h6 := h4.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE hcard) (mul_nonneg hp0 hp1))
  rw [hv, inv_mul_le_iff₀ (by positivity)]
  exact h6

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
