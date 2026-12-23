module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Shape

/-! Average the shapes over the sites. In the base window each average is at most a fixed multiple of one chain with at most three marks, so all site errors vanish on average and all site values stay bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {l : Filter ι} {U : Ultrafilter ι}

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {F : Reading I} {q : I → ℝ}

theorem tail_start (χ f ψ b : I → ℝ) (hF : Measurable F) (hq : 0 ≤ q) :
    ∑ x, ENNReal.ofReal (χ x) * act (mix g (spot x) f) (act (tail g ψ b x) F) q ≤
      act (arm g f ψ b) (fun r => spent ψ q r * (spent χ q r * F r)) q := by
  have hH : Measurable fun r => spent χ q r * F r := (measurable_spent χ q).mul hF
  have hA (y : I) : Measurable (act (arm g (spot y) ψ b) F) := measurable_act _ hF
  have hB (x y : I) := measurable_act (mix g (spot x) (spot y)) (hA y)
  have hs (x : I) : act (mix g (spot x) f) (act (tail g ψ b x) F) q =
      ∑ y, ENNReal.ofReal (ψ y) *
        act (mix g (spot x) f) (act (mix g (spot x) (spot y)) (act (arm g (spot y) ψ b) F)) q := by
    rw [show act (tail g ψ b x) F = fun r => ∑ y, ENNReal.ofReal (ψ y) *
        act (mix g (spot x) (spot y)) (act (arm g (spot y) ψ b) F) r from funext fun r => by
      rw [tail,act_blend]
      exact Finset.sum_congr rfl fun y _ => by rw [act_cat _ _ hF],
      Marks.act_sum _ Finset.univ (f := fun y r => ENNReal.ofReal (ψ y) *
        act (mix g (spot x) (spot y)) (act (arm g (spot y) ψ b) F) r)
        fun y _ => (hB x y).const_mul _]
    exact Finset.sum_congr rfl fun y _ => act_scale _ (hB x y) _ _
  simp only [hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (cross_start g ψ f ψ b hH hq)
  simp only [mul_left_comm _ (ENNReal.ofReal (ψ y)),← Finset.mul_sum]
  rw [legs_start g χ f (spot y) (hA y),← mix_flip g f (spot y) (measurable_act _ hH)]
  exact mul_le_mul_right (Marks.below _ hq fun r hr _ => spent_in χ q hF hr) _
end

namespace Place
variable (A : Place P) (n : ℕ)

/-- The unit of a shape: a single unit for one path and a double unit for two. -/
def scale (x : A.I) : Shape → ℝ
  | .leg | .arm => A.single x
  | _ => A.double x

theorem scale_nonneg (x : A.I) (t : Shape) : 0 ≤ A.scale x t := by
  cases t <;> first | exact A.single_nonneg x | exact A.double_nonneg x

/-- The weight of a site as an extended number. -/
def odds (x : A.I) : ℝ≥0∞ := ENNReal.ofReal (A.weight x)

/-- The operator of a shape in the base windows. -/
abbrev frame (t : Shape) (x : A.I) : Kernel A.I := t.kernel A.graph A.w (A.marks n) A.w x

/-- The scaled value of f behind a shape in the base windows. -/
def view (t : Shape) (f : (A.I → ℝ) → ℝ≥0∞) (x : A.I) : ℝ≥0∞ :=
  ENNReal.ofReal (A.scale x t) * (act (A.frame n t x) (fun r => Z A.graph r * f r) 1 / Z A.graph 1)

theorem view_average {D : ℝ} (hD : A.weight * A.single ≤ D • A.w) (t : Shape)
    {f : (A.I → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∑ x, A.odds x * A.view n t f x ≤ ENNReal.ofReal (max D 1) *
      after (A.full n) 1 fun r => spent (A.full n).V 1 r^t.order * f r := by
  let F : Reading A.I := fun r => Z A.graph r * f r
  let V := (A.full n).V
  have hF : Measurable F := (measurable_Z A.graph).mul hf
  have h₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (max D 1) := ENNReal.one_le_ofReal.mpr (le_max_right ..)
  have hψ (r : A.I → ℝ) : spent (A.marks n) 1 r ≤ spent V 1 r := A.spent_le (A.marks_le n) 1 r
  have hχ (r : A.I → ℝ) : spent A.centre 1 r ≤ spent V 1 r := A.spent_le (A.centre_le n) 1 r
  have hs (u : A.I → ℝ) (hu : 0 ≤ u) (x : A.I) (X : ℝ≥0∞) :
      A.odds x * (ENNReal.ofReal (u x) * (X / Z A.graph 1)) =
        ENNReal.ofReal ((A.weight * u) x) * X / Z A.graph 1 := by
    rw [odds,← mul_assoc,← ENNReal.ofReal_mul (A.weight_nonneg x),mul_div_assoc]
    rfl
  have hd (X : A.I → ℝ≥0∞) : ∑ x, ENNReal.ofReal ((A.weight * A.single) x) * X x ≤
      ENNReal.ofReal (max D 1) * ∑ x, ENNReal.ofReal (A.w x) * X x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul' (A.ordinary x)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((hD x).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (A.ordinary x)))) _
  suffices h : ∑ x, ENNReal.ofReal ((A.weight * fun x => A.scale x t) x) *
      act (A.frame n t x) F 1 ≤ ENNReal.ofReal (max D 1) *
        act (mix A.graph A.w A.w) (fun r => Z A.graph r * (spent V 1 r^t.order * f r)) 1 by
    simp only [view,hs (fun x => A.scale x t) fun x => A.scale_nonneg x t]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [after,div_eq_mul_inv,← mul_assoc]
    exact mul_le_mul_left h _
  have hT (e : (A.I → ℝ) → ℝ≥0∞) (he : ∀ r, e r ≤ spent V 1 r^t.order * f r) :
      act (mix A.graph A.w A.w) (fun r => Z A.graph r * e r) 1 ≤
        act (mix A.graph A.w A.w) (fun r => Z A.graph r * (spent V 1 r^t.order * f r)) 1 :=
    Marks.below _ zero_le_one fun r _ _ => mul_le_mul_right (he r) _
  have hw {X : ℝ≥0∞} {Y : ℝ≥0∞} (h : X ≤ Y) : X ≤ ENNReal.ofReal (max D 1) * Y :=
    h.trans (le_mul_of_one_le_left' h₁)
  have hχF : Measurable fun r => spent A.centre 1 r * F r := (measurable_spent ..).mul hF
  have hψχF : Measurable fun r => spent (A.marks n) 1 r * (spent A.centre 1 r * F r) :=
    (measurable_spent ..).mul hχF
  cases t
  · refine (hd _).trans (mul_le_mul_right ?_ _)
    rw [show ∑ x, ENNReal.ofReal (A.w x) * act (A.frame n .leg x) F 1 = _ from
      act_start A.graph A.w A.w 1 F]
    exact hT f fun r => by simp [Shape.order]
  · refine (hd _).trans (mul_le_mul_right ?_ _)
    rw [show ∑ x, ENNReal.ofReal (A.w x) * act (A.frame n .arm x) F 1 = _ from
      arm_start A.graph (A.marks n) A.w A.w hF 1,arm_lag _ _ _ _ hF]
    simp only [F,mul_left_comm _ (Z A.graph _)]
    exact hT _ fun r => by
      rw [Shape.order,pow_one]; exact mul_le_mul_left (hψ r) _
  · refine hw ?_
    simp only [frame,Shape.kernel,act_cat _ _ hF]
    rw [show ∑ x, ENNReal.ofReal ((A.weight * fun x => A.scale x .legs) x) *
      act (mix A.graph (spot x) A.w) (act (mix A.graph (spot x) A.w) F) 1 = _ from
      legs_start A.graph A.centre A.w A.w hF 1]
    simp only [F,mul_left_comm _ (Z A.graph _)]
    exact hT _ fun r => by
      rw [Shape.order,pow_one]; exact mul_le_mul_left (hχ r) _
  · refine hw ?_
    simp only [frame,Shape.kernel,act_cat _ _ hF]
    refine (cross_start A.graph A.centre A.w (A.marks n) A.w hF zero_le_one).trans ?_
    rw [arm_lag _ _ _ _ hχF]
    simp only [F,mul_left_comm _ (Z A.graph _)]
    refine hT _ fun r => ?_
    rw [Shape.order,pow_two,← mul_assoc]
    exact mul_le_mul_left (mul_le_mul' (hψ r) (hχ r)) _
  · refine hw ?_
    simp only [frame,Shape.kernel,act_cat _ _ hF]
    refine (arms_start A.graph A.centre (A.marks n) A.w (A.marks n) A.w hF zero_le_one).trans ?_
    rw [arm_lag _ _ _ _ hψχF]
    simp only [F,mul_left_comm _ (Z A.graph _)]
    refine hT _ fun r => ?_
    rw [Shape.order,pow_three,mul_assoc,mul_assoc]
    exact mul_le_mul' (hψ r) (mul_le_mul' (hψ r) (mul_le_mul_left (hχ r) _))
  · refine hw ?_
    simp only [frame,Shape.kernel,act_cat _ _ hF]
    refine (tail_start A.graph A.centre A.w (A.marks n) A.w hF zero_le_one).trans ?_
    rw [arm_lag _ _ _ _ hψχF]
    simp only [F,mul_left_comm _ (Z A.graph _)]
    refine hT _ fun r => ?_
    rw [Shape.order,pow_three,mul_assoc,mul_assoc]
    exact mul_le_mul' (hψ r) (mul_le_mul' (hψ r) (mul_le_mul_left (hχ r) _))
end Place

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
