module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Reference
import Mathlib.Tactic

/-! Removing the collar from the table of a cube changes the expected reading
by a small multiple of the volume, uniform-phase-diagram/center/predict.md,
lines 57–66. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {m d : ℕ}

theorem continuous_power {X : Type*} [TopologicalSpace X] {F : X → ℝ} (hF : Continuous F) (n : ℕ) :
    Continuous fun x => F x ^ n := hF.pow n

/-- The part of a table which starts in the inner cube. -/
def cut (m d : ℕ) (a : ↥(touch m) → ℝ) (b : ↥(touch m)) : ℝ :=
  if b.val.1 ∈ core m d then a b else 0

/-- The part of a table which starts in the collar. -/
def rim (m d : ℕ) (a : ↥(touch m) → ℝ) (b : ↥(touch m)) : ℝ :=
  if b.val.1 ∈ core m d then 0 else a b

theorem cut_add_rim (a : ↥(touch m) → ℝ) (b : ↥(touch m)) : cut m d a b + rim m d a b = a b := by
  unfold cut rim
  split_ifs <;> simp

theorem cut_mul_rim (a : ↥(touch m) → ℝ) (b : ↥(touch m)) : cut m d a b * rim m d a b = 0 := by
  unfold cut rim
  split_ifs <;> simp

theorem sum_sq_cut_le {a : ↥(touch m) → ℝ} (ha : ∀ b, |a b| ≤ 1) :
    ∑ b, cut m d a b ^ 2 ≤ 3 * (m:ℝ)^3 := by
  have hs (b : ↥(touch m)) : cut m d a b ^ 2 ≤ 1 := by
    unfold cut
    split_ifs
    · exact (sq_le_one_iff_abs_le_one _).mpr (ha b)
    · norm_num
  refine (Finset.sum_le_sum fun b _ => hs b).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  exact_mod_cast card_touch_le m

theorem sum_sq_rim_le (hd : 1 ≤ d) {a : ↥(touch m) → ℝ} (ha : ∀ b, |a b| ≤ 1) :
    ∑ b, rim m d a b ^ 2 ≤ 18 * d * (m:ℝ)^2 := by
  classical
  let S := (cube m).filter fun y => depth m y ≤ d - 1
  have hs (b : ↥(touch m)) : rim m d a b ^ 2 ≤ if b.val.1 ∈ S then 1 else 0 := by
    unfold rim
    split_ifs with h1 h2 h2
    · norm_num
    · norm_num
    · exact (sq_le_one_iff_abs_le_one _).mpr (ha b)
    · exfalso
      apply h1
      rw [← depth_lt_iff (left_mem b)]
      by_contra hn
      exact h2 (Finset.mem_filter.mpr ⟨left_mem b, by omega⟩)
  refine (Finset.sum_le_sum fun b _ => hs b).trans ?_
  rw [Finset.sum_coe_sort (touch m) fun e => if e.1 ∈ S then (1:ℝ) else 0, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : (((touch m).filter fun e => e.1 ∈ S).card : ℝ) ≤ 3 * S.card := by
    have hs : ((touch m).filter fun e => e.1 ∈ S) ⊆ S ×ˢ (Finset.univ : Finset (Fin 3)) :=
      fun e he => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2, Finset.mem_univ _⟩
    have h := Finset.card_le_card hs
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at h
    exact_mod_cast h
  have hS := card_collar m (d - 1)
  rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel] at hS
  calc _ ≤ 3 * (S.card : ℝ) := hc
    _ ≤ 3 * (6 * d * (m:ℝ)^2) := mul_le_mul_of_nonneg_left hS (by norm_num)
    _ = 18 * d * (m:ℝ)^2 := by ring

/-- The current minus its prediction. -/
def residual (β : ℝ) (h : i ≠ j) (m : ℕ) (a : ↥(touch m) → ℝ) (ω : ↥(cube m) → Spin N) : ℝ :=
  current i j β m a ω - predict β h m (current i j β m a) ω

theorem continuous_residual (h : i ≠ j) (a : ↥(touch m) → ℝ) :
    Continuous (residual (N := N) β h m a) :=
  (continuous_current β m a).sub (continuous_predict h (continuous_current β m a))

theorem predict_eq (h : i ≠ j) (F : (↥(cube m) → Spin N) → ℝ) (ω : ↥(cube m) → Spin N) :
    predict β h m F ω = ∫ y, F (move h (site m) y ω) ∂orbitLaw h (site m) (energy β m) ω :=
  cond_eq h (site m) (energy β m) F ω

theorem predict_residual_sq (h : i ≠ j) (a : ↥(touch m) → ℝ) (ω : ↥(cube m) → Spin N) :
    predict β h m (fun ω => residual β h m a ω ^ 2) ω = spread β h m a ω := by
  have hE := continuous_energy (N := N) β m
  have hJ := continuous_current (N := N) (i := i) (j := j) β m a
  have hp := orbitLaw_probability h (site m) hE ω
  have hs := cond_steady h (site m) (energy (N := N) β m) (current i j β m a)
  let x := predict β h m (current i j β m a) ω
  have hx (y : ↥(interior m) → Circle) :
      residual β h m a (move h (site m) y ω) = current i j β m a (move h (site m) y ω) - x :=
    congrArg (current i j β m a (move h (site m) y ω) - ·) (hs y ω)
  have i1 := integrable_cond h (site m) hE hJ ω
  have i2 := integrable_cond h (site m) hE (continuous_power hJ 2) ω
  have hq (y : ↥(interior m) → Circle) : residual β h m a (move h (site m) y ω) ^ 2 =
      current i j β m a (move h (site m) y ω) ^ 2 -
        2 * x * current i j β m a (move h (site m) y ω) + x^2 := by
    rw [hx]
    ring
  rw [predict_eq]
  simp only [hq]
  have i3 : Integrable (fun y => 2 * x * current i j β m a (move h (site m) y ω))
    (orbitLaw h (site m) (energy β m) ω) := i1.const_mul _
  have i4 : Integrable (fun y => current i j β m a (move h (site m) y ω) ^ 2 -
    2 * x * current i j β m a (move h (site m) y ω)) (orbitLaw h (site m) (energy β m) ω) := i2.sub i3
  rw [integral_add i4 (integrable_const _), integral_sub i2 i3, integral_const_mul,
    integral_const, probReal_univ, one_smul, ← predict_eq]
  change _ = cond h (site m) (energy β m) (fun ω => current i j β m a ω ^ 2) ω - x^2
  rw [cond_eq]
  change _ - 2 * x * x + x^2 = _
  ring

variable (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hm : 0 < m) (h : i ≠ j)
include hβ hz hm

theorem refer_spread (a : ↥(touch m) → ℝ) :
    refer N β m (spread β h m a) = refer N β m (fun ω => residual β h m a ω ^ 2) := by
  rw [← refer_predict hβ hz hm h (continuous_power (continuous_residual h a) 2)]
  exact congrArg _ (funext fun ω => (predict_residual_sq h a ω).symm)

theorem refer_spread_eq (a : ↥(touch m) → ℝ) :
    refer N β m (spread β h m a) = refer N β m (fun ω => current i j β m a ω ^ 2) -
      refer N β m (fun ω => predict β h m (current i j β m a) ω ^ 2) := by
  have hJ := continuous_current (N := N) (i := i) (j := j) β m a
  rw [← refer_predict hβ hz hm h (continuous_power hJ 2)]
  exact refer_sub (F := predict β h m fun ω => current i j β m a ω ^ 2)
    (continuous_predict h (continuous_power hJ 2)) (continuous_power (continuous_predict h hJ) 2)

theorem refer_residual_sq_le (a : ↥(touch m) → ℝ) :
    refer N β m (fun ω => residual β h m a ω ^ 2) ≤ β * ∑ b, a b ^ 2 := by
  rw [← refer_spread hβ hz hm h, refer_spread_eq hβ hz hm h, Finset.mul_sum]
  have h1 := refer_current_sq_le hβ hz hm h a
  have h2 := refer_nonneg (N := N) (β := β) (m := m)
    (F := fun ω => predict β h m (current i j β m a) ω ^ 2) fun ω => sq_nonneg _
  linarith

omit hβ hz hm in
theorem residual_split (d : ℕ) (a : ↥(touch m) → ℝ) (ω : ↥(cube m) → Spin N) :
    residual β h m a ω = residual β h m (cut m d a) ω + residual β h m (rim m d a) ω := by
  have hs (ω : ↥(cube m) → Spin N) : current i j β m a ω =
      current i j β m (cut m d a) ω + current i j β m (rim m d a) ω := by
    simp only [current, flow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← cut_add_rim (d := d) a b]
    ring
  have hE := continuous_energy (N := N) β m
  have hp : predict β h m (current i j β m a) ω = predict β h m (current i j β m (cut m d a)) ω +
      predict β h m (current i j β m (rim m d a)) ω := by
    rw [predict_eq, predict_eq, predict_eq]
    simp only [hs]
    exact integral_add (integrable_cond h (site m) hE (continuous_current β m _) ω)
      (integrable_cond h (site m) hE (continuous_current β m _) ω)
  rw [residual, residual, residual, hp, hs]
  ring

/-- The conditional variance loses little when the collar is removed. -/
theorem refer_spread_cut_le (hd : 1 ≤ d) {a : ↥(touch m) → ℝ} (ha : ∀ b, |a b| ≤ 1) :
    refer N β m (spread β h m (cut m d a)) ≤ refer N β m (spread β h m a) +
      15 * β * m^3 * Real.sqrt (d / m) := by
  let U := residual (N := N) β h m (cut m d a)
  let V := residual (N := N) β h m (rim m d a)
  have cU : Continuous U := continuous_residual h _
  have cV : Continuous V := continuous_residual h _
  rw [refer_spread hβ hz hm h, refer_spread hβ hz hm h]
  have hsum : refer N β m (fun ω => residual β h m a ω ^ 2) =
      refer N β m (fun ω => U ω ^ 2) + 2 * refer N β m (fun ω => U ω * V ω) +
        refer N β m (fun ω => V ω ^ 2) := by
    have he : (fun ω => residual (N := N) β h m a ω ^ 2) =
        fun ω => (U ω ^ 2 + 2 * (U ω * V ω)) + V ω ^ 2 := funext fun ω => by
      rw [residual_split h d a ω]
      ring
    have c1 : Continuous fun ω => U ω ^ 2 := cU.pow 2
    have c2 : Continuous fun ω => 2 * (U ω * V ω) := continuous_const.mul (cU.mul cV)
    have c3 : Continuous fun ω => V ω ^ 2 := cV.pow 2
    rw [he, refer_add (F := fun ω => U ω ^ 2 + 2 * (U ω * V ω)) (c1.add c2) c3, refer_add c1 c2,
      refer_mul]
  have hc := refer_mul_sq_le (N := N) (β := β) cU cV
  have hu := (refer_residual_sq_le hβ hz hm h (cut m d a)).trans
    (mul_le_mul_of_nonneg_left (sum_sq_cut_le ha) hβ.le)
  have hv := (refer_residual_sq_le hβ hz hm h (rim m d a)).trans
    (mul_le_mul_of_nonneg_left (sum_sq_rim_le hd ha) hβ.le)
  have hu0 : 0 ≤ refer N β m (fun ω => U ω ^ 2) := refer_nonneg fun ω => sq_nonneg _
  have hv0 : 0 ≤ refer N β m (fun ω => V ω ^ 2) := refer_nonneg fun ω => sq_nonneg _
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hdr : (0:ℝ) ≤ d / m := by positivity
  have hsq : Real.sqrt (d / m) ^ 2 = d / m := Real.sq_sqrt hdr
  have hb : (refer N β m fun ω => U ω * V ω)^2 ≤ (15 / 2 * β * m^3 * Real.sqrt (d / m))^2 := by
    calc _ ≤ _ := hc
      _ ≤ (β * (3 * (m:ℝ)^3)) * (β * (18 * d * (m:ℝ)^2)) := mul_le_mul hu hv hv0 (by positivity)
      _ = 54 * β^2 * m^6 * (d / m) := by
        field_simp
        ring
      _ ≤ (15 / 2)^2 * β^2 * m^6 * (d / m) := by
        have : 0 ≤ β^2 * (m:ℝ)^6 * (d / m) := by positivity
        nlinarith
      _ = _ := by
        rw [mul_pow, hsq]
        ring
  have hl := abs_le_of_sq_le_sq hb (by positivity)
  rw [hsum]
  linarith [(abs_le.mp hl).1]

/-- The expected truncated reading in terms of the inner table. -/
theorem refer_reading_le (hd : 1 ≤ d) (hdm : d ≤ m) {a : ↥(touch m) → ℝ} (ha : ∀ b, |a b| ≤ 1)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    refer N β m (reading β h m Λ a) ≤
      refer N β m (tension i j β m (cut m d a)) -
        refer N β m (fun ω => current i j β m (cut m d a) ω ^ 2) +
        refer N β m (fun ω => predict β h m (current i j β m (cut m d a)) ω ^ 2) +
        33 * β * m^3 * Real.sqrt (d / m) + 432 * β^2 * m^6 / Λ := by
  have hE := continuous_energy (N := N) β m
  have hJ := continuous_current (N := N) (i := i) (j := j) β m a
  have cS := continuous_spread (N := N) β h m a
  have cT (a : ↥(touch m) → ℝ) := continuous_tension (N := N) (i := i) (j := j) β m a
  have h1 (ω : ↥(cube m) → Spin N) : reading β h m Λ a ω ≤
      (tension i j β m a ω - spread β h m a ω) +
        Λ⁻¹ * predict β h m (fun ω => current i j β m a ω ^ 4) ω := by
    have hs0 := spread_nonneg (N := N) β h m a ω
    have hs1 : spread β h m a ω ^ 2 ≤ predict β h m (fun ω => current i j β m a ω ^ 4) ω := by
      have h2 : spread β h m a ω ≤ cond h (site m) (energy β m) (fun ω => current i j β m a ω ^ 2) ω :=
        sub_le_self _ (sq_nonneg _)
      refine (pow_le_pow_left₀ hs0 h2 2).trans ((sq_cond_le h (site m) hE (continuous_power hJ 2) ω).trans_eq ?_)
      refine congrFun (congrArg _ (funext fun ω => ?_)) ω
      ring
    have h3 : spread β h m a ω - min (spread β h m a ω) Λ ≤ Λ⁻¹ * spread β h m a ω ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hΛ]
      rcases le_total (spread β h m a ω) Λ with hh | hh
      · rw [min_eq_left hh, sub_self, zero_mul]
        exact sq_nonneg _
      · rw [min_eq_right hh]
        nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hh), sq_nonneg Λ]
    have h4 := mul_le_mul_of_nonneg_left hs1 (inv_nonneg.mpr hΛ.le)
    unfold reading
    linarith
  have cP := continuous_predict (N := N) (β := β) (m := m) h (continuous_power hJ 4)
  have c1 : Continuous fun ω => tension i j β m a ω - spread β h m a ω := (cT a).sub cS
  have h2 := refer_mono (N := N) (β := β) (continuous_reading β h m Λ a)
    (G := fun ω => (tension i j β m a ω - spread β h m a ω) +
      Λ⁻¹ * predict β h m (fun ω => current i j β m a ω ^ 4) ω)
    (c1.add (continuous_const.mul cP)) h1
  rw [refer_add (F := fun ω => tension i j β m a ω - spread β h m a ω) c1
    (G := fun ω => Λ⁻¹ * predict β h m (fun ω => current i j β m a ω ^ 4) ω)
    (continuous_const.mul cP), refer_sub (cT a) cS, refer_mul,
    refer_predict hβ hz hm h (continuous_power hJ 4)] at h2
  have h3 := refer_current_fourth_le hβ hz hm h a
  have hs : ∑ b, β * a b ^ 2 ≤ β * (3 * (m:ℝ)^3) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    refine (Finset.sum_le_sum fun b _ => (sq_le_one_iff_abs_le_one _).mpr (ha b)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    exact_mod_cast card_touch_le m
  have hs0 : 0 ≤ ∑ b, β * a b ^ 2 := Finset.sum_nonneg fun b _ => by positivity
  have h4 : Λ⁻¹ * refer N β m (fun ω => current i j β m a ω ^ 4) ≤ 432 * β^2 * m^6 / Λ := by
    rw [inv_mul_eq_div]
    refine div_le_div_of_nonneg_right (h3.trans ?_) hΛ.le
    calc 48 * (∑ b, β * a b ^ 2)^2 ≤ 48 * (β * (3 * (m:ℝ)^3))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 2) (by norm_num)
      _ = 432 * β^2 * m^6 := by ring
  have h5 := refer_spread_cut_le hβ hz hm h hd ha
  have h6 := refer_spread_eq hβ hz hm h (cut m d a)
  have h7 : refer N β m (tension i j β m a) ≤ refer N β m (tension i j β m (cut m d a)) +
      18 * β * m^3 * Real.sqrt (d / m) := by
    have hp (ω : ↥(cube m) → Spin N) : tension i j β m a ω ≤
        tension i j β m (cut m d a) ω + β * (18 * d * (m:ℝ)^2) := by
      have he : tension i j β m a ω - tension i j β m (cut m d a) ω =
          ∑ b, β * rim m d a b ^ 2 * contact i j (ω (left m b)) (ω (right m b)) := by
        simp only [tension, cost, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        have h8 := cut_add_rim (d := d) a b
        have h9 := cut_mul_rim (d := d) a b
        rw [← h8]
        linear_combination 2 * β * contact i j (ω (left m b)) (ω (right m b)) * h9
      have hle : (∑ b, β * rim m d a b ^ 2 * contact i j (ω (left m b)) (ω (right m b))) ≤
          β * ∑ b, rim m d a b ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (by positivity)
          (le_of_abs_le (abs_contact_le h _ _))
      have := mul_le_mul_of_nonneg_left (sum_sq_rim_le hd ha) hβ.le
      linarith
    have hr := refer_mono (N := N) (β := β) (cT a)
      (G := fun ω => tension i j β m (cut m d a) ω + β * (18 * d * (m:ℝ)^2))
      ((cT (cut m d a)).add continuous_const) hp
    rw [refer_add (cT _) continuous_const, refer_const] at hr
    refine hr.trans (add_le_add le_rfl ?_)
    have hmr : (0:ℝ) < m := by exact_mod_cast hm
    have h10 : (d:ℝ) / m ≤ Real.sqrt (d / m) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h11 : (d:ℝ) / m ≤ 1 := (div_le_one hmr).mpr (by exact_mod_cast hdm)
      have h12 : (0:ℝ) ≤ d / m := by positivity
      nlinarith
    calc β * (18 * d * (m:ℝ)^2) = 18 * β * m^3 * (d / m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h10 (by positivity)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
