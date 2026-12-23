module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Load
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Lapse
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Remaining

/-! The weighted time after the radii of a prefix, as an integral over the
continuation. A first power is at most a small multiple of the continuation
plus a high power, and the high power is a sum over tuples of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Bridge Bridge.Chain Bridge.Chain.Adaptive
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E) {r : I → ℝ}

theorem lapse_integral (hr : 0 ≤ r) (u b y : I) :
    ∫ h, lapse r y h ∂Marked.law g r u b = pairResponse g r u b y / 2 := by
  rw [← time_law g hr u b y]
  refine integral_congr_ae ?_
  filter_upwards [Marked.law_bound g u b hr] with h hh
  exact max_eq_right (sub_nonneg.mpr (hh.2 y))

/-- The weighted time after the radii r. -/
def later (w : I → ℝ) (r : I → ℝ) (h : History I) : ℝ := ∑ y, w y * lapse r y h

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem lapse_le (hr : r ≤ 1) {h : History I} (hh : 0 ≤ h 0) (y : I) : lapse r y h ≤ 1 :=
  max_le zero_le_one (by have h1 : r y ≤ 1 := hr y; have h2 : 0 ≤ h 0 y := hh y; linarith only [h1,h2])

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem lapse_prod_le (hr : r ≤ 1) {h : History I} (hh : 0 ≤ h 0) (t : List I) :
    (t.map fun x => lapse r x h).prod ≤ 1 := by
  induction t with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons,List.prod_cons]
    calc lapse r x h * (t.map fun x => lapse r x h).prod ≤ 1 * 1 :=
          mul_le_mul (lapse_le hr hh x) ih (lapse_product_nonneg r t h) zero_le_one
      _ = 1 := one_mul 1

theorem integrable_lapse_prod (hr : 0 ≤ r) (hr' : r ≤ 1) (u b : I) (t : List I) :
    Integrable (fun h => (t.map fun x => lapse r x h).prod) (Marked.law g r u b) := by
  have := Marked.law_finite g u b hr
  refine Integrable.mono' (integrable_const (1:ℝ))
    (lapse_product_measurable r t).aestronglyMeasurable ?_
  filter_upwards [Marked.law_bound g u b hr] with h hh
  rw [Real.norm_of_nonneg (lapse_product_nonneg r t h)]
  exact lapse_prod_le hr' hh.1 t

omit [Fintype E] in
theorem one_power {S ε : ℝ} (hS : 0 ≤ S) (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    S ≤ ε + S^m / ε^(m-1) := by
  rcases le_or_gt S ε with h | h
  · exact le_add_of_le_of_nonneg h (by positivity)
  · have hk : ε^(m-1) ≤ S^(m-1) := pow_le_pow_left₀ hε.le h.le _
    have he : S^m = S * S^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
    have hp : 0 < ε^(m-1) := pow_pos hε _
    have : S ≤ S^m / ε^(m-1) := by
      rw [le_div_iff₀ hp,he]
      exact mul_le_mul_of_nonneg_left hk hS
    linarith only [this,hε]

omit [Fintype E] [DecidableEq I] in
theorem later_power (w : I → ℝ) (h : History I) (m : ℕ) :
    later w r h ^ m = ∑ t : Fin m → I, (∏ j, w (t j)) *
      ((List.ofFn t).map fun x => lapse r x h).prod := by
  rw [later,← Fin.prod_const,Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib,List.map_ofFn,List.prod_ofFn]
  rfl

theorem later_integral (hr : 0 ≤ r) (hr' : r ≤ 1) (w : I → ℝ) (hw : 0 ≤ w) (u b : I)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ∫ h, later w r h ∂Marked.law g r u b ≤ ε * response g r u b +
      (ε^(m-1))⁻¹ * ∑ t : Fin m → I, (∏ j, w (t j)) *
        ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law g r u b := by
  have := Marked.law_finite g u b hr
  have hi (t : List I) := integrable_lapse_prod g hr hr' u b t
  have hl : Integrable (later w r) (Marked.law g r u b) := by
    refine integrable_finsetSum _ fun y _ => ?_
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
      (hi [y]).const_mul (w y)
  have hp (h : History I) : 0 ≤ later w r h :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (le_max_left _ _)
  have hpow : Integrable (fun h => later w r h ^ m) (Marked.law g r u b) := by
    simp_rw [later_power]
    exact integrable_finsetSum _ fun t _ => (hi _).const_mul _
  have hb := integral_mono hl ((integrable_const ε).add (hpow.div_const (ε^(m-1))))
    fun h => one_power (hp h) hε hm
  simp only [Pi.add_apply] at hb
  rw [integral_add (integrable_const ε) (hpow.div_const _),integral_const,
    Marked.law_real g u b hr,smul_eq_mul,integral_div] at hb
  refine hb.trans (le_of_eq ?_)
  rw [mul_comm (response g r u b) ε,div_eq_inv_mul]
  congr 2
  simp_rw [later_power]
  rw [integral_finsetSum _ fun t _ => (hi _).const_mul _]
  exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _

theorem later_eq (hr : 0 ≤ r) (w : I → ℝ) (u b : I) :
    ∫ h, later w r h ∂Marked.law g r u b = ∑ y, w y * (pairResponse g r u b y / 2) := by
  have := Marked.law_finite g u b hr
  have hi (y : I) : Integrable (fun h => w y * lapse r y h) (Marked.law g r u b) := by
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (integrable_const (r y)) (measurable_lapse r y).aestronglyMeasurable ?_
    filter_upwards [Marked.law_bound g u b hr] with h hh
    rw [Real.norm_of_nonneg (show 0 ≤ lapse r y h from le_max_left _ _)]
    have h1 : 0 ≤ h 0 y := hh.1 y
    exact max_le (hr y) (by linarith only [h1])
  unfold later
  rw [integral_finsetSum _ fun y _ => hi y]
  exact Finset.sum_congr rfl fun y _ => by rw [integral_const_mul,lapse_integral g hr]

/-- The marks on a weight after the radii r, linearised at one high moment. -/
theorem beat_linear (hr : 0 ≤ r) (hr' : r ≤ 1) (w : I → ℝ) (hw : 0 ≤ w) (τ : I → ℝ≥0∞) (u : I)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ∑ y, ENNReal.ofReal (w y) * Long.Cone.Order.beat g τ u y r ≤
      ENNReal.ofReal ε * Long.Cone.Order.leg g τ u r +
        ENNReal.ofReal (ε^(m-1))⁻¹ * ∑ b, τ b * ENNReal.ofReal (∑ t : Fin m → I,
          (∏ j, w (t j)) * ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
            ∂Marked.law g r u b) := by
  have hpr (b y : I) : 0 ≤ pairResponse g r u b y / 2 :=
    div_nonneg (pairResponse_nonneg g hr _ _ _) zero_le_two
  have hT (b : I) : 0 ≤ ∑ t : Fin m → I, (∏ j, w (t j)) *
      ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law g r u b :=
    Finset.sum_nonneg fun t _ => mul_nonneg (Finset.prod_nonneg fun j _ => hw _)
      (integral_nonneg fun h => lapse_product_nonneg r _ h)
  have hs : ∑ y, ENNReal.ofReal (w y) * Long.Cone.Order.beat g τ u y r =
      ∑ b, τ b * ENNReal.ofReal (∫ h, later w r h ∂Marked.law g r u b) := by
    simp only [Long.Cone.Order.beat,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [later_eq g hr,ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hw y) (hpr b y),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by
      rw [ENNReal.ofReal_mul (hw y)]; ring
  rw [hs,Long.Cone.Order.leg,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hb := later_integral g hr hr' w hw u b hε hm
  calc τ b * ENNReal.ofReal (∫ h, later w r h ∂Marked.law g r u b)
      ≤ τ b * ENNReal.ofReal (ε * response g r u b + (ε^(m-1))⁻¹ * ∑ t : Fin m → I,
          (∏ j, w (t j)) * ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
            ∂Marked.law g r u b) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_add (mul_nonneg hε.le (response_nonneg _ _ _ _))
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _)) (hT b)),
        ENNReal.ofReal_mul hε.le,ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hε.le _))]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
