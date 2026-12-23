module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Deficit

/-! A marked chain is a chain weighted by the time it spends in the window of the mark. Averaging the legs and arms at a site over the site joins them to one marked chain, and the marks only gain when their time is measured from the original radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r s : I → ℝ} {F : Reading I} {k : Kernel I}

/-- The time spent in the window ψ while the radii fall from q to r. -/
def spent (ψ q r : I → ℝ) : ℝ≥0∞ := Marks.lag (fun i => ENNReal.ofReal (ψ i)) q r

omit [DecidableEq I] in
theorem measurable_spent (ψ q : I → ℝ) : Measurable (spent ψ q) := Marks.measurable_lag _ _

omit [DecidableEq I] in
theorem spent_mono (ψ : I → ℝ) (hr : r ≤ q) (s : I → ℝ) : spent ψ r s ≤ spent ψ q s :=
  Finset.sum_le_sum fun i _ => mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (sub_le_sub_right (hr i) _)) _

omit [DecidableEq I] in
theorem spent_anti (ψ q : I → ℝ) (hr : r ≤ s) : spent ψ q s ≤ spent ψ q r :=
  Finset.sum_le_sum fun i _ => mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (sub_le_sub_left (hr i) _)) _

omit [Fintype I] in
theorem bare_reverse (a b : I) (u : List I) : bare g a b u.reverse = bare g b a u := by
  cases u with
  | nil => rfl
  | cons i s =>
    rcases s.eq_nil_or_concat with rfl | ⟨s,x,rfl⟩
    · simp only [List.reverse_singleton,bare,finish_nil]
      exact if_congr and_comm rfl rfl
    · have h₁ : (i :: (s ++ [x])).reverse = x :: (s.reverse ++ [i]) := by simp
      simp only [List.concat_eq_append,h₁,bare,finish_append,finish_cons,finish_nil,
        rate_reverse g i x s]
      exact if_congr and_comm rfl rfl

omit [Fintype I] in
theorem bare_flip (a b : I) (hF : Measurable F) : act (bare g a b) F = act (bare g b a) F := by
  funext q
  rw [act,act,← (List.reverse_involutive.toPerm _).tsum_eq]
  exact tsum_congr fun u => by
    change bare g a b u.reverse * integrate u.reverse F q = _
    rw [bare_reverse,integrate_reverse u hF]

/-- A chain may be followed from either end. -/
theorem mix_flip (v w : I → ℝ) (hF : Measurable F) :
    act (mix g v w) F = act (mix g w v) F := by
  funext q
  rw [mix_apply,mix_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [bare_flip g b a hF,mul_left_comm]

omit [Fintype I] in
theorem spend_in (x : I) (T : ℝ) (hF : Measurable F) (hr : 0 ≤ r) :
    ENNReal.ofReal (T - r x) * act k F r ≤ act k (spend x T F) r := by
  rw [← act_scale k hF]
  exact Marks.below k hr fun s _ hs =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (sub_le_sub_left (hs x) _)) _

/-- A mark measured before a path gains when it is measured after it. -/
theorem spent_in (ψ q : I → ℝ) (hF : Measurable F) (hr : 0 ≤ r) :
    spent ψ q r * act k F r ≤ act k (fun s => spent ψ q s * F s) r := by
  rw [← act_scale k hF]
  exact Marks.below k hr fun s _ hs => mul_le_mul_left (spent_anti ψ q hs) _

theorem spent_sum (ψ q : I → ℝ) (hF : Measurable F) (p : I → ℝ) :
    ∑ y, ENNReal.ofReal (ψ y) * act k (spend y (q y) F) p =
      act k (fun s => spent ψ q s * F s) p := by
  have hm (y : I) := measurable_spend y (q y) hF
  simp only [← act_scale k (hm _)]
  rw [← Marks.act_sum k Finset.univ (f := fun y s => ENNReal.ofReal (ψ y) * spend y (q y) F s)
    fun y _ => (hm y).const_mul _]
  refine congrArg (fun H => act k H p) (funext fun s => ?_)
  simp only [spent,Marks.lag,Finset.sum_mul,spend,mul_assoc]

/-- An arm is a chain with one mark. -/
theorem arm_lag (v ψ b : I → ℝ) (hF : Measurable F) (q : I → ℝ) :
    act (arm g v ψ b) F q = act (mix g v b) (fun r => spent ψ q r * F r) q := by
  rw [act_arm g v ψ b hF,← spent_sum ψ q hF]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mix_flip g v (spot y) (measurable_act _ hF),two_legs_mix g v b y hF]
  rfl

/-- The average of two legs at one site. -/
theorem legs_start (χ f h : I → ℝ) (hF : Measurable F) (q : I → ℝ) :
    ∑ x, ENNReal.ofReal (χ x) * act (mix g (spot x) f) (act (mix g (spot x) h) F) q =
      act (mix g f h) (fun r => spent χ q r * F r) q := by
  rw [← spent_sum χ q hF]
  exact Finset.sum_congr rfl fun x _ => by rw [two_legs_mix g f h x hF]; rfl

/-- The average of a leg and an arm at one site. -/
theorem cross_start (χ f ψ b : I → ℝ) (hF : Measurable F) (hq : 0 ≤ q) :
    ∑ x, ENNReal.ofReal (χ x) * act (mix g (spot x) f) (act (arm g (spot x) ψ b) F) q ≤
      act (arm g f ψ b) (fun r => spent χ q r * F r) q := by
  have hm (y : I) : Measurable (act (mix g (spot y) b) F) := measurable_act _ hF
  have hn (x y : I) := measurable_act (mix g (spot x) (spot y)) (hm y)
  have hs (x : I) : act (mix g (spot x) f) (act (arm g (spot x) ψ b) F) q =
      ∑ y, ENNReal.ofReal (ψ y) *
        act (mix g (spot x) f) (act (mix g (spot x) (spot y)) (act (mix g (spot y) b) F)) q := by
    rw [funext (act_arm g (spot x) ψ b hF),Marks.act_sum _ Finset.univ (f := fun y r =>
      ENNReal.ofReal (ψ y) * act (mix g (spot x) (spot y)) (act (mix g (spot y) b) F) r)
        fun y _ => (hn x y).const_mul _]
    exact Finset.sum_congr rfl fun y _ => act_scale _ (hn x y) _ _
  simp only [hs,Finset.mul_sum]
  rw [Finset.sum_comm,act_arm g f ψ b (F := fun r => spent χ q r * F r) ((measurable_spent χ q).mul hF)]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [mul_left_comm _ (ENNReal.ofReal (ψ y)),← Finset.mul_sum]
  rw [legs_start g χ f (spot y) (hm y)]
  exact mul_le_mul_right (Marks.below _ hq fun r hr _ => spent_in χ q hF hr) _

/-- The average of two arms at one site. -/
theorem arms_start (χ φ a ψ b : I → ℝ) (hF : Measurable F) (hq : 0 ≤ q) :
    ∑ x, ENNReal.ofReal (χ x) * act (arm g (spot x) φ a) (act (arm g (spot x) ψ b) F) q ≤
      act (arm g a ψ b) (fun r => spent φ q r * (spent χ q r * F r)) q := by
  have hH : Measurable fun r => spent χ q r * F r := (measurable_spent χ q).mul hF
  have hA (x : I) : Measurable (act (arm g (spot x) ψ b) F) := measurable_act _ hF
  have hB (x y : I) := measurable_act (mix g (spot x) (spot y)) (hA x)
  refine le_trans ?_ (cross_start g φ a ψ b hH hq)
  simp only [act_arm g _ φ a (hA _),Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [mul_left_comm _ (ENNReal.ofReal (φ y)),← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  simp only [act_comm (mix g (spot _) (spot y)) (mix g (spot y) a) (hA _)]
  simp only [← act_scale _ (hB _ y)]
  rw [← Marks.act_sum _ Finset.univ (f := fun x r => ENNReal.ofReal (χ x) *
    act (mix g (spot x) (spot y)) (act (arm g (spot x) ψ b) F) r) fun x _ => (hB x y).const_mul _]
  refine Marks.below _ hq fun r hr hu => (cross_start g χ (spot y) ψ b hF hr).trans ?_
  exact Marks.below _ hr fun s _ _ => mul_le_mul_left (spent_mono χ hu s) _

/-- Marked chains are ordinary chains weighted by their total time. -/
theorem arms_iterate (b ψ : I → ℝ) (m : ℕ) (hF : Measurable F) (h : r ≤ q)
    (hr : 0 ≤ r) : iterate (arm g b ψ b) m F r ≤
      iterate (mix g b b) m (fun s => spent ψ q s^m * F s) r := by
  induction m generalizing r with
  | zero => simp [iterate]
  | succ m ih =>
    have hm (n : ℕ) : Measurable fun s => spent ψ q s^n * F s :=
      ((measurable_spent ψ q).pow_const n).mul hF
    rw [iterate,iterate,arm_lag g b ψ b (measurable_chain hF m)]
    refine Marks.below _ hr fun s hs hu => ?_
    refine (mul_le_mul' (spent_mono ψ h s) (ih (hu.trans h) hs)).trans ?_
    rw [← Marks.iterate_scale _ _ (hm m)]
    refine Marks.iterate_below _ _ hs fun p _ hp => ?_
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_left (spent_anti ψ q hp) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
