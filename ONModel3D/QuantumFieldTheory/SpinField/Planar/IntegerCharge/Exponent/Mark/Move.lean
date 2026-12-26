module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Law

/-! Attach all three labelled times to the path ending at the
distinguished leg. Interchanging the two word integrals leaves those
times on that same path, with the remaining radii as its initial data. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge MeasureTheory Filter
open Bridge.Chain
open Bridge.Chain.Adaptive (lapse)
open Bridge.Occupation (time)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

private def labels {n : ℕ} (f : Fin n → I) (i : Fin n) : I → ℝ≥0∞ :=
  Pi.single (f i) 1

private theorem read_product (a b : I) {n : ℕ} (f : Fin n → I) {q : I → ℝ}
    (hq : 0 ≤ q) (hQ : q ≤ 1) {A : Chain.Reading I} (hm : Measurable A)
    {G : (I → ℝ) → ℝ} (hc : Continuous G) (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ G r)
    (ha : ∀ r, 0 ≤ r → r ≤ 1 → A r = Z g r * ENNReal.ofReal (G r)) :
    act (Marks.assigned (labels f) Finset.univ (bare g a b)) A q =
      Z g q * ENNReal.ofReal (∫ s, (∏ i, lapse q (f i) s) * G (s 0) ∂Marked.law g q a b) := by
  let D (r : I → ℝ) := ∏ i, max 0 (q (f i) - r (f i))
  have hd : Continuous D :=
    continuous_finsetProd _ fun i _ =>
      continuous_const.max (continuous_const.sub (continuous_apply (f i)))
  have hp (r : I → ℝ) : 0 ≤ D r := Finset.prod_nonneg fun _ _ => le_max_left _ _
  have he (r : I → ℝ) : Marks.price (labels f) Finset.univ q r = ENNReal.ofReal (D r) := by
    unfold D
    rw [Marks.price, ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_max_left _ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Marks.lag, Finset.sum_eq_single_of_mem (f i) (Finset.mem_univ _)]
    · rw [labels, Pi.single_eq_same, one_mul, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
    exact fun j _ hj => by rw [labels, Pi.single_eq_of_ne hj, zero_mul]
  rw [Marks.assigned_eq _ _ _ hm]
  refine read_end g a b hq hQ (f := fun r => D r * G r) (hd.mul hc)
    (fun r hr hu => mul_nonneg (hp r) (hn r hr (hu.trans hQ))) ?_
  intro r hr hu
  rw [he, ha r hr hu, ENNReal.ofReal_mul (hp r), mul_left_comm]

theorem move (x t u v : I) (f : Fin 3 → I) {F : (I → ℝ) → ℝ}
    (hc : Continuous F) (hn : ∀ q, 0 ≤ q → q ≤ 1 → 0 ≤ F q)
    (hb : ∀ q, 0 ≤ q → q ≤ 1 →
      (∫ s, ∏ i, lapse q (f i) s ∂Marked.law g q v x) ≤ F q) :
    (∫ s, ∏ i, time (f i) s ∂single g x t u v) ≤
      ∫ s, F (s 0) ∂Marked.law g 1 u t := by
  let B := Marks.assigned (labels f) Finset.univ (bare g v x)
  have hb' : act (bare g u t) (act B (Z g)) 1 ≤
      act (bare g u t) (fun q => Z g q * ENNReal.ofReal (F q)) 1 := by
    refine act_mono le_rfl zero_le_one le_rfl ?_
    intro q hq hu
    have he := read_product g v x f hq hu (measurable_Z g)
      (G := fun _ => 1) continuous_const (fun _ _ _ => zero_le_one) (by simp)
    simp only [mul_one] at he
    exact he.trans_le (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hb q hq hu)) _)
  have he := (congrFun (act_comm B (bare g u t) (measurable_Z g)) 1).trans_le hb'
  unfold B at he
  rw [read_product g v x f zero_le_one le_rfl (measurable_act _ (measurable_Z g))
      (continuous_response g u t) (fun _ _ _ => response_nonneg ..)
      (fun _ hq _ => read_simple g u t hq),
    read_end g u t zero_le_one le_rfl hc hn (fun _ _ _ => rfl)] at he
  have hF : 0 ≤ ∫ s, F (s 0) ∂Marked.law g 1 u t :=
    integral_nonneg_of_ae ((Marked.law_bound g u t zero_le_one).mono fun _ hs => hn _ hs.1 hs.2)
  rw [integral_single]
  refine le_trans (le_of_eq ?_) ((ENNReal.ofReal_le_ofReal_iff hF).mp
    ((ENNReal.mul_le_mul_iff_right (Z_pos g 1).ne' (Z_top g 1)).mp he))
  refine integral_congr_ae ?_
  filter_upwards [Marked.law_bound g v x zero_le_one] with s hs
  refine congrArg (· * response g (s 0) u t) (Finset.prod_congr rfl fun i _ => ?_)
  rw [Occupation.time_eq hs.1 hs.2, lapse, max_eq_right (sub_nonneg.mpr (hs.2 _))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
end
