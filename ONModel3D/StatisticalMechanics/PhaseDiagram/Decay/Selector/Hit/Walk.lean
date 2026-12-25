module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Vacuum
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Observe
import Mathlib.Tactic

/-! The walks in the radii are at most the paths in the squared radii, plateau/hit.md, (1).
One visit in the radii is half the primitive in the squared radius, with the product of the
radii as the Jacobian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter MeasureTheory Set Function
open scoped ENNReal Topology
open Graph.Bridge
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open FixedCenter.Large.Wick (sweep walk sweep_add sweep_sum sweep_nonneg continuous_walk summable_walk)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {q : I → ℝ}

omit [Fintype I] in
/-- One visit in the squared radii. -/
theorem sweep_sq {f : (I → ℝ) → ℝ} (hf : Continuous f) (h0 : ∀ r, 0 ≤ f r) (hq : ∀ x, 0 < q x)
    (x : I) : ENNReal.ofReal (sweep x f fun y => √(q y)) = ENNReal.ofReal √(q x) *
      ∫⁻ s in Ioo 0 (q x), ENNReal.ofReal (1 / (2 * √s)) *
        ENNReal.ofReal (f fun y => √(update q x s y)) := by
  have hx := hq x
  have hsx := Real.sqrt_pos.mpr hx
  have hu (s : ℝ) : (fun y => √(update q x s y)) = update (fun y => √(q y)) x √s := by
    funext y
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  have hc : Continuous fun t : ℝ => f (update (fun y => √(q y)) x t) :=
    hf.comp (continuous_const.update x continuous_id)
  have h1 : ENNReal.ofReal (∫ t in (0:ℝ)..√(q x), f (update (fun y => √(q y)) x t)) =
      ∫⁻ t in Ioo 0 √(q x), ENNReal.ofReal (f (update (fun y => √(q y)) x t)) := by
    rw [intervalIntegral.integral_of_le hsx.le, ← restrict_Ioo_eq_restrict_Ioc,
      ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_Icc (a := 0) (b := √(q x))).mono_set
        Ioo_subset_Icc_self) (ae_of_all _ fun t => h0 _)]
  have himg : (fun s => √s) '' Ioo 0 (q x) = Ioo 0 √(q x) := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.sqrt_pos.mpr hs.1, Real.sqrt_lt_sqrt hs.1.le hs.2⟩
    · intro ht
      refine ⟨t ^ 2, ⟨pow_pos ht.1 2, ?_⟩, Real.sqrt_sq ht.1.le⟩
      exact (Real.lt_sqrt ht.1.le).mp ht.2
  have h2 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 (q x)) (f := fun s => √s)
    (f' := fun s => 1 / (2 * √s)) measurableSet_Ioo
    (fun s hs => (Real.hasDerivAt_sqrt hs.1.ne').hasDerivWithinAt)
    (fun s hs t ht hst => (Real.sqrt_inj hs.1.le ht.1.le).mp hst)
    fun t => ENNReal.ofReal (f (update (fun y => √(q y)) x t))
  rw [himg] at h2
  rw [sweep, ENNReal.ofReal_mul hsx.le, h1, h2]
  refine congrArg _ (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_)
  rw [hu, abs_of_nonneg (by positivity)]

theorem product_update (q : I → ℝ) (x : I) {s : ℝ} (hs : 0 < s) :
    √(q x) * (1 / (2 * √s) * product (update q x s)) = 1 / 2 * product q := by
  have h1 := Real.sqrt_pos.mpr hs
  have h2 : product (update q x s) = √s * ∏ y ∈ Finset.univ.erase x, √(q y) := by
    rw [product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), update_self]
    refine congrArg _ (Finset.prod_congr rfl fun y hy => ?_)
    rw [update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [h2, product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  field_simp

/-- One visit of a bounded function. -/
theorem sweep_le {f : (I → ℝ) → ℝ} (hf : Continuous f) (h0 : ∀ r, 0 ≤ f r) {k : ℝ≥0∞} {H : Reading I}
    (hH : Measurable H) (h : ∀ r : I → ℝ, (∀ x, 0 < r x) →
      ENNReal.ofReal (f fun y => √(r y)) ≤ k * ENNReal.ofReal (product r) * H r)
    (hq : ∀ x, 0 < q x) (x : I) : ENNReal.ofReal (sweep x f fun y => √(q y)) ≤
      k * ENNReal.ofReal (1 / 2 * product q) * primitive x H q := by
  have hm : Measurable fun s => H (update q x s) := hH.comp (measurable_change x q)
  rw [sweep_sq hf h0 hq x, primitive, ← lintegral_const_mul _ hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hu (y : I) : 0 < update q x s y := by
    by_cases hy : y = x
    · subst hy; simpa using hs.1
    · simpa [hy] using hq y
  have hp := product_pos hu
  have h1 := Real.sqrt_pos.mpr hs.1
  rw [← product_update q x hs.1, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right (mul_le_mul_right (h _ hu) _) _).trans_eq ?_
  ring

variable (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (S : Finset I)

omit [Fintype I] in
theorem off_couple (hJ : ∀ e, 0 ≤ J e) (S : Finset I) (x y : I) :
    Stiffness.Markov.off (couple u v J) (S : Set I) x y =
      2 * (graph u v (cut u v J S) (cut_nonneg u v hJ S)).jump x y := by
  rw [Stiffness.Markov.off_apply, jump_cut u v hJ, couple_jump hJ]
  split_ifs <;> simp

include h in
/-- The first walks are at most all paths in the squared radii. -/
theorem walks_le (z : I) (n : ℕ) : ∀ (x : I) (q : I → ℝ), (∀ x, 0 < q x) →
    ENNReal.ofReal (∑ m ∈ Finset.range n, walk (Stiffness.Markov.off (couple u v J) (S : Set I))
      (Stiffness.Mark.pin (Stiffness.Predict.vacuum (N := N) (couple u v J) 0) z) m x
        fun y => √(q y)) ≤
      Duration.Cut.scale i j ^ Fintype.card I * ENNReal.ofReal (1 / 2 * product q) *
        act (bare (graph u v (cut u v J S) (cut_nonneg u v hJ S)) x z)
          (vacancy (graph u v J hJ) i j) q := by
  let K := Stiffness.Markov.off (couple u v J) (S : Set I)
  let G := Stiffness.Mark.pin (Stiffness.Predict.vacuum (N := N) (couple u v J) 0) z
  let c := Duration.Cut.scale i j ^ Fintype.card I
  let g := graph u v (cut u v J S) (cut_nonneg u v hJ S)
  let W := vacancy (graph u v J hJ) i j
  have hW : Measurable W := measurable_vacancy _ i j
  have hK (x y : I) : 0 ≤ K x y := Stiffness.Markov.off_nonneg (couple_nonneg hJ) _ x y
  have cG (x : I) : Continuous (G x) := Stiffness.Predict.continuous_pin_vacuum z x
  have hG (x : I) (r : I → ℝ) : 0 ≤ G x r := Stiffness.Predict.pin_vacuum_nonneg z x r
  have cw (m : ℕ) (x : I) : Continuous (walk K G m x) := continuous_walk cG m x
  have hw (m : ℕ) : ∀ (x : I) (r : I → ℝ), 0 ≤ walk K G m x r := by
    induction m with
    | zero => exact fun x r => sweep_nonneg x (hG x) r
    | succ m ih => exact fun x r => sweep_nonneg x (fun r => Finset.sum_nonneg fun a _ =>
        mul_nonneg (hK x a) (ih a r)) r
  induction n with
  | zero => intro x q _; simp
  | succ n ih =>
    intro x q hq
    let V (a : I) (r : I → ℝ) : ℝ := ∑ m ∈ Finset.range n, walk K G m a r
    have cV (a : I) : Continuous (V a) := continuous_finsetSum _ fun m _ => cw m a
    have hV (a : I) (r : I → ℝ) : 0 ≤ V a r := Finset.sum_nonneg fun m _ => hw m a r
    let f (r : I → ℝ) : ℝ := G x r + ∑ a, K x a * V a r
    have cs : Continuous fun r : I → ℝ => ∑ a, K x a * V a r :=
      continuous_finsetSum _ fun a _ => continuous_const.mul (cV a)
    have cf : Continuous f := (cG x).add cs
    have hf (r : I → ℝ) : 0 ≤ f r :=
      add_nonneg (hG x r) (Finset.sum_nonneg fun a _ => mul_nonneg (hK x a) (hV a r))
    have e1 (r : I → ℝ) : ∑ m ∈ Finset.range (n + 1), walk K G m x r = sweep x f r := by
      have cm (m : ℕ) : Continuous fun r : I → ℝ => ∑ a, K x a * walk K G m a r :=
        continuous_finsetSum _ fun a _ => continuous_const.mul (cw m a)
      have e2 : (fun r : I → ℝ => ∑ a, K x a * V a r) =
          fun r => ∑ m ∈ Finset.range n, ∑ a, K x a * walk K G m a r := by
        funext r
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      rw [Finset.sum_range_succ', congrFun (sweep_add x (cG x) cs) r, e2,
        congrFun (sweep_sum x (Finset.range n) cm) r, add_comm]
      rfl
    let H (r : I → ℝ) : ℝ≥0∞ := (if x = z then W r else 0) +
      ∑ a, ENNReal.ofReal (g.jump x a) * act (bare g a z) W r
    have hH : Measurable H := by
      refine Measurable.add ?_ (Finset.measurable_fun_sum _ fun a _ =>
        (measurable_act _ hW).const_mul _)
      split_ifs
      exacts [hW, measurable_const]
    have hb (r : I → ℝ) (hr : ∀ x, 0 < r x) :
        ENNReal.ofReal (f fun y => √(r y)) ≤ c * ENNReal.ofReal (product r) * H r := by
      have hp := product_pos hr
      simp only [f, H]
      rw [ENNReal.ofReal_add (hG x _) (Finset.sum_nonneg fun a _ => mul_nonneg (hK x a) (hV a _)),
        ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (hK x a) (hV a _), mul_add, Finset.mul_sum]
      refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun a _ => ?_)
      · by_cases hx : x = z
        · simp only [G, Stiffness.Mark.pin, hx, ite_true]
          exact vacuum_vacancy h hJ hr
        · simp [G, Stiffness.Mark.pin, hx]
      · have h1 : K x a = 2 * g.jump x a := off_couple hJ S x a
        rw [ENNReal.ofReal_mul (hK x a), h1, ENNReal.ofReal_mul zero_le_two]
        refine (mul_le_mul_right (ih a r hr) _).trans_eq ?_
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1 / 2)]
        have h2 : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) = 1 := by
          rw [← ENNReal.ofReal_mul zero_le_two]
          norm_num
        calc _ = ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) * (c * ENNReal.ofReal (product r) *
              (ENNReal.ofReal (g.jump x a) * act (bare g a z) W r)) := by ring
          _ = _ := by rw [h2, one_mul]
    rw [e1, act_step g hW x z q]
    exact sweep_le cf hf hH hb hq x

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
