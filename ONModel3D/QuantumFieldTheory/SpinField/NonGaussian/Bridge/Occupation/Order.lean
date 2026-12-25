module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Odd

/-! The order of two double labels on one open chain,
large-charge/orderhit.md (3). The antisymmetric six-point difference is at
most four times the second moment of the marks: the vacuum correlation of
the two double labels left by the chain is a subsolution of the first-step
identity of either six-point moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

open MeasureTheory Sector Arm StatisticalMechanics.PhaseDiagram XY XY.Current
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

/-- A continuous nonnegative supersolution of the first-step identity
bounds the path integral. -/
theorem integral_le {Q : I → ℝ} {T F : I → (I → ℝ) → ℝ}
    (ht : ∀ a, Continuous (T a)) (hf : ∀ a, Continuous (F a))
    (hnt : ∀ a q, 0 ≤ q → q ≤ Q → 0 ≤ T a q)
    (hnf : ∀ a q, 0 ≤ q → q ≤ Q → 0 ≤ F a q)
    (hs : ∀ a q, 0 ≤ q → q ≤ Q →
      (∫ t in (0 : ℝ)..q a, T a (Function.update q a t)) +
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, F j (Function.update q a t) ≤ F a q)
    (a : I) (h : History I) (hh : 0 ≤ h 0) (hQ : h 0 ≤ Q) :
    Walk.integral g T a h ≤ ENNReal.ofReal (F a (h 0)) := by
  refine Walk.series_le g (F := Walk.lift F) (Walk.measurable_last ht) ?_ a h hh hQ
  intro i u hu hl
  have hv (j : I) (t : ℝ) (hm : t ∈ Set.Icc 0 (u 0 i)) :
      0 ≤ F j (Function.update (u 0) i t) :=
    hnf j _ (record_nonneg hu hm.1) ((record_le hm.2).trans hl)
  have hw (t : ℝ) (hm : t ∈ Set.Icc 0 (u 0 i)) : 0 ≤ T i (Function.update (u 0) i t) :=
    hnt i _ (record_nonneg hu hm.1) ((record_le hm.2).trans hl)
  have hz : 0 ≤ u 0 i := hu i
  have hd : Walk.last T i u = ENNReal.ofReal (∫ t in (0 : ℝ)..u 0 i, T i (Function.update (u 0) i t)) :=
    hold_real i (ht i) u hu (fun q h₀ h₁ => hnt i q h₀ (h₁.trans hl))
  rw [Walk.step_real g hf i u hu (fun j q h₀ h₁ => hnf j q h₀ (h₁.trans hl)),hd,
    ← ENNReal.ofReal_add (intervalIntegral.integral_nonneg hz hw)
      (Finset.sum_nonneg fun j _ =>
        mul_nonneg (g.jump_nonneg _ _) (intervalIntegral.integral_nonneg hz (hv j)))]
  exact ENNReal.ofReal_le_ofReal (hs i _ hu hl)

/-- The labels left by the chain cost at most the full moment, in which
the two ends of the chain are external labels of opposite sign. -/
theorem remainder_le (a b : I) (p n : I → ℕ) :
    (∫⁻ h, ENNReal.ofReal (tagged g (h 0) p n) ∂Walk.paths g a b (initial 1)) ≤
      ENNReal.ofReal (tagged g 1 (p + unit a) (n + unit b)) := by
  rw [Walk.paths_stop g a b (initial 1) (continuous_tagged g p n)]
  refine integral_le g (Q := 1) (F := fun i q => tagged g q (p + unit i) (n + unit b))
    (Walk.stop_continuous b (continuous_tagged g p n))
    (fun i => continuous_tagged g (p + unit i) (n + unit b)) ?_
    (fun _ q _ _ => tagged_nonneg g q _ _) ?_ a (initial 1) zero_le_one le_rfl
  · intro i q _ _
    rw [Walk.stop]
    split
    · exact tagged_nonneg g q p n
    · exact le_rfl
  · intro i q hq _
    have he := tagged_step g q hq p (n + unit b) i
    change _ ≤ tagged g q (p + Pi.single i 1) (n + unit b)
    rw [he]
    refine add_le_add ?_ le_rfl
    have hi (k : I → ℕ) : 0 ≤ ∫ t in (0:ℝ)..q i, tagged g (Function.update q i t) p k :=
      intervalIntegral.integral_nonneg (hq i) fun t _ => tagged_nonneg g _ _ _
    by_cases hb : i = b
    · subst i
      have hn : n + unit b - Pi.single b 1 = n := funext fun i => Nat.add_sub_cancel _ _
      simp only [Walk.stop,ite_true,hn]
      refine le_mul_of_one_le_left (hi n) ?_
      rw [Pi.add_apply,unit,Pi.single_eq_same]
      exact_mod_cast Nat.le_add_left 1 (n b)
    · simp only [Walk.stop,ite_eq_right hb,intervalIntegral.integral_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (hi _)

/-- The unit radius moment of two marks consists of the two orders. -/
theorem two_moment_eq (a b x y : I) :
    moment g a b [x,y] = (tagged g 1 (unit b + double x) (unit a + double y) +
      tagged g 1 (unit b + double y) (unit a + double x)) / 4 := by
  have he (z : I) (w : List I) (p n : I → ℕ) : marked g (z::w) p n 1 =
      (marked g w (p + double z) n 1 + marked g w p (n + double z) 1) / 2 := by
    rw [marked_cons g zero_le_one,Pi.one_apply,sub_self,zero_mul,zero_add]
  have hu {p n : I → ℕ} (h : ∑ i, p i ≠ ∑ i, n i) : marked g [] p n 1 = 0 := unbalanced g h 1
  rw [moment,active,ContinuousMap.add_apply]
  simp only [he]
  rw [hu (p := unit b + unit a + double x + double y) (n := 0)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + unit a + double x) (n := 0 + double y)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + unit a + double y) (n := 0 + double x)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + unit a) (n := 0 + double x + double y)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + double x + double y) (n := 0 + unit a)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b) (n := 0 + unit a + double x + double y)
      (by simp [Finset.sum_add_distrib])]
  simp only [zero_add]
  change _ = (marked g [] (unit b + double x) (unit a + double y) 1 +
    marked g [] (unit b + double y) (unit a + double x) 1) / 4
  ring

/-- The exact second moment together with what is left in the vacuum. -/
theorem second_eq (a b x y : I) :
    vacuum g 1 * (∫ h, time x h * time y h ∂law g a b) +
      (∫⁻ h, ENNReal.ofReal (tagged g (h 0) (double x) (double y))
        ∂Walk.paths g a b (initial 1)).toReal / 2 = moment g a b [x,y] := by
  have hn (h : History I) : 0 ≤ time x h * time y h := mul_nonneg (time_bound _ _).1 (time_bound _ _).1
  have hm : Measurable (fun h : History I => time x h * time y h) :=
    (time_measurable x).mul (time_measurable y)
  have hv : Measurable (fun h : History I => ENNReal.ofReal (vacuum g (h 0) * (time x h * time y h))) :=
    (((continuous_vacuum g).measurable.comp (measurable_pi_apply 0)).mul hm).ennreal_ofReal
  have he := identity g a b [x,y]
  have hs : (∫⁻ h, ENNReal.ofReal (marked g [x,y] 0 0 (h 0)) ∂Walk.paths g a b (initial 1)) =
      (∫⁻ h, ENNReal.ofReal (vacuum g (h 0) * (time x h * time y h)) ∂Walk.paths g a b (initial 1)) +
        ENNReal.ofReal (1/2) * ∫⁻ h, ENNReal.ofReal (tagged g (h 0) (double x) (double y))
          ∂Walk.paths g a b (initial 1) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left hv]
    refine lintegral_congr_ae ?_
    filter_upwards [Walk.paths_bound g a b (h := initial 1) zero_le_one] with h hh
    have hl : h 0 ≤ 1 := hh.2
    have hp : 0 ≤ (1 - h 0 x) * (1 - h 0 y) :=
      mul_nonneg (sub_nonneg.mpr (hl x)) (sub_nonneg.mpr (hl y))
    have hq : (0:ℝ) ≤ 1/2 := by norm_num
    rw [two_marks g x y hh.1,time_eq hh.1 hl,time_eq hh.1 hl,← ENNReal.ofReal_mul hq,
      ← ENNReal.ofReal_add (mul_nonneg (vacuum_pos _ _).le hp)
        (mul_nonneg hq (tagged_nonneg _ _ _ _))]
    congr 1
    ring
  rw [hs] at he
  have hf := (he.trans_ne ENNReal.ofReal_ne_top)
  have ht := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hf le_self_add) (ne_top_of_le_ne_top hf le_add_self),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (moment_nonneg g a b _)] at ht
  rw [read g a b hm hn,mul_div_cancel₀ _ (vacuum_pos g 1).ne',← ht]
  ring

private theorem remainder_real (a b : I) (p n : I → ℕ) :
    (∫⁻ h, ENNReal.ofReal (tagged g (h 0) p n) ∂Walk.paths g a b (initial 1)).toReal ≤
      tagged g 1 (p + unit a) (n + unit b) :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (remainder_le g a b p n)).trans_eq
    (ENNReal.toReal_ofReal (tagged_nonneg _ _ _ _))

omit [DecidableEq I] in
private theorem tagged_comm (q : I → ℝ) (p n : I → ℕ) : tagged g q p n = tagged g q n p := by
  rw [tagged_eq,tagged_eq,residual_comm]

/-- The antisymmetric six-point difference costs two marks. -/
theorem order (a b x y : I) :
    |fourier g.charge g.coupling (evaluation b * evaluation x ^ 2 / (evaluation a * evaluation y ^ 2)) -
      fourier g.charge g.coupling (evaluation a * evaluation x ^ 2 / (evaluation b * evaluation y ^ 2))|
      ≤ 4 * ∫ h, time x h * time y h ∂law g a b := by
  have hr (c d u v : I) : tagged g 1 (unit c + double u) (unit d + double v) =
      vacuum g 1 * fourier g.charge g.coupling
        (evaluation c * evaluation u ^ 2 / (evaluation d * evaluation v ^ 2)) := by
    rw [tagged_eq,residual_one,monomial_mul,monomial_mul,charge_unit,charge_unit,charge_double,
      charge_double]
  have he := second_eq g a b x y
  have h₁ := remainder_real g a b (double x) (double y)
  have h₂ := remainder_real g a b (double y) (double x)
  simp only [tagged_comm g _ (double y) (double x)] at h₂
  rw [two_moment_eq,tagged_comm g 1 (unit b + double y)] at he
  rw [add_comm (double x),add_comm (double y)] at h₁
  rw [add_comm (double x),add_comm (double y),tagged_comm] at h₂
  rw [hr] at he h₁ h₂
  rw [hr] at he
  have hv := vacuum_pos g 1
  refine le_of_mul_le_mul_left ?_ hv
  rw [← abs_of_pos hv,← abs_mul,abs_of_pos hv,mul_sub,abs_le]
  constructor <;> linarith only [he,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation
end
