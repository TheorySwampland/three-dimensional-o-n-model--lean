module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Remaining
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Reading

/-! The next stage of a marked chain at fixed radii. The remaining path to a terminal weight is an ordinary response, and a further mark on it is half of a pair response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ τ φ : I → ℝ≥0∞} {q r : I → ℝ} {u : I} {Φ Ψ : I → Reading I}

/-- The ordinary leg from u to the terminal weight. -/
def leg (τ : I → ℝ≥0∞) (u : I) (r : I → ℝ) : ℝ≥0∞ :=
  ∑ b, τ b * ENNReal.ofReal (response g r u b)

/-- The path from u to the terminal weight with one time mark at y. -/
def beat (τ : I → ℝ≥0∞) (u y : I) (r : I → ℝ) : ℝ≥0∞ :=
  ∑ b, τ b * ENNReal.ofReal (pairResponse g r u b y / 2)

theorem act_vacuum (hq : 0 ≤ q) (a b : I) :
    act (bare g a b) (Z g) q = ENNReal.ofReal (response g q a b) * Z g q := by
  have h := bare_act g (F := 1) measurable_one q a b
  rwa [mul_one,Marked.total_one g hq,mul_comm] at h

theorem stop_leg (hq : 0 ≤ q) (τ : I → ℝ≥0∞) (u : I) :
    stop g τ (Z g) u q = leg g τ u q * Z g q := by
  simp only [stop,hop,leg,act_vacuum g hq,Finset.sum_mul,mul_assoc]

theorem timed_vacuum (hq : 0 ≤ q) (a b x : I) :
    timed x (bare g a b) (Z g) q = ENNReal.ofReal (pairResponse g q a b x / 2) * Z g q := by
  have hm : Measurable fun r : I → ℝ => ENNReal.ofReal (q x - r x) :=
    (measurable_const.sub (measurable_pi_apply x)).ennreal_ofReal
  have h := bare_act g hm q a b
  have he : timed x (bare g a b) (Z g) q =
      act (bare g a b) (Z g * fun r => ENNReal.ofReal (q x - r x)) q := by
    unfold timed spend
    exact congrArg (fun F => act (bare g a b) F q) (funext fun r => mul_comm ..)
  rw [he,h,Marked.law_total g q a b hm,← time_law g hq,mul_comm]
  congr 1
  refine (ofReal_integral_eq_lintegral_ofReal
    (integrable_end g hq a b (F := fun r => q x - r x)
      (continuous_const.sub (continuous_apply x))) ?_).symm
  filter_upwards [Marked.law_bound g a b hq] with t ht
  exact sub_nonneg.mpr (ht.2 x)

/-- One mark before the terminal weight. -/
theorem hop_stop (hq : 0 ≤ q) (φ τ : I → ℝ≥0∞) (u : I) :
    hop g φ (stop g τ (Z g)) u q = (∑ y, φ y * beat g τ u y q) * Z g q := by
  simp only [hop,Finset.sum_mul,mul_assoc]
  refine Finset.sum_congr rfl fun y _ => congrArg (φ y * ·) ?_
  have hm (b : I) : Measurable (act (bare g y b) (Z g)) := measurable_act _ (measurable_Z g)
  rw [act_reverse g u y (measurable_stop g τ (measurable_Z g) y)]
  change act (bare g y u) (fun r => ∑ b, τ b * act (bare g y b) (Z g) r) q = _
  rw [beat,Marks.act_sum _ _ fun b _ => (hm b).const_mul _,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [act_scale _ (hm b),Signed.two_legs g u b y (measurable_Z g),timed_vacuum g hq,mul_assoc]

omit [DecidableEq I] in
theorem measurable_leg (τ : I → ℝ≥0∞) (u : I) : Measurable (leg g τ u) :=
  Finset.measurable_sum _ fun b _ => (continuous_response g u b).measurable.ennreal_ofReal.const_mul _

omit [DecidableEq I] in
theorem measurable_beat (τ : I → ℝ≥0∞) (u y : I) : Measurable (beat g τ u y) :=
  Finset.measurable_sum _ fun b _ =>
    ((continuous_pairResponse g u b y).div_const 2).measurable.ennreal_ofReal.const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
