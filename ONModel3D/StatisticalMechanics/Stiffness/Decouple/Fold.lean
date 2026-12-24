module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope.Mean
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Turn
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Disintegrate
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A smooth function of the environment along the rotation of one spin. The
rotation of the spin turns the quadrant angle by the same amount, up to the
product of the two signs, and the function is Lipschitz across the folds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory
open Color
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open Local (p_swirl q_swirl axisP axisQ)
open Walk (swirlAt_self swirlAt_of_ne swirlAt_add continuous_swirlAt)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {E : Axes N} {x : Site} {σ : SpinConfiguration N} {S : Finset Site}
  {G : SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ} {C : ℝ}

/-- The product of the signs of the two coordinates of the spin at x. -/
def side (E : Axes N) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  sign (Frozen.signs (axisP E) σ x) * sign (Frozen.signs (axisQ E) σ x)

theorem sign_signs (u : Spin N) (σ : SpinConfiguration N) (x : Site) :
    sign (Frozen.signs u σ x) * |⟪u.val, (σ x).val⟫_ℝ| = ⟪u.val, (σ x).val⟫_ℝ := by
  by_cases h : 0 ≤ ⟪u.val, (σ x).val⟫_ℝ
  · have h1 : Frozen.signs u σ x = true := decide_eq_true h
    simp [h1, sign, abs_of_nonneg h]
  · have h1 : Frozen.signs u σ x = false := decide_eq_false h
    simp [h1, sign, abs_of_neg (not_le.mp h)]

theorem side_mul_self (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    side E x σ * side E x σ = 1 := by
  have h (b : Bool) : sign b * sign b = 1 := by rw [← sq, sign_sq]
  rw [side, mul_mul_mul_comm, h, h, one_mul]

theorem abs_side (E : Axes N) (x : Site) (σ : SpinConfiguration N) : |side E x σ| = 1 := by
  rw [side, abs_mul, Frozen.sign_abs, Frozen.sign_abs, one_mul]

theorem paint_self (E : Axes N) (σ : SpinConfiguration N) :
    paint E (Frozen.signs (axisP E) σ) (Frozen.signs (axisQ E) σ) (cover E σ) = σ :=
  ext_config (base_paint E _ _ σ)
    (fun x => (congrFun (coordinate_p_paint E _ _ σ) x).trans (sign_signs (axisP E) σ x))
    fun x => (congrFun (coordinate_q_paint E _ _ σ) x).trans (sign_signs (axisQ E) σ x)

/-- The environment after the rotation of one spin. -/
theorem cover_swirlAt (E : Axes N) (x : Site) (t : ℝ) (σ : SpinConfiguration N) :
    cover E (swirlAt E x t σ) = cover E (swirlAt E x (side E x σ * t) (cover E σ)) := by
  have h := Cut.Slope.paint_swirlAt E (Frozen.signs (axisP E) σ) (Frozen.signs (axisQ E) σ) x
    (side E x σ * t) (cover E σ)
  rw [paint_self] at h
  have h1 : sign (Frozen.signs (axisP E) σ x) * sign (Frozen.signs (axisQ E) σ x) *
      (side E x σ * t) = t := by
    rw [← mul_assoc]
    change side E x σ * side E x σ * t = t
    rw [side_mul_self, one_mul]
  rw [h1] at h
  rw [← h, cover_paint]

theorem continuous_turn (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    Continuous fun t : ℝ => swirlAt E x t σ := by
  have h1 : Continuous fun t : ℝ => ((t, σ) : ℝ × SpinConfiguration N) :=
    continuous_id.prodMk continuous_const
  have h2 := (continuous_swirlAt E x).comp h1
  exact h2

theorem eventually_covered (hσ : σ ∈ covered E) (hp : 0 < ⟪E.p, (σ x).val⟫_ℝ)
    (hq : 0 < ⟪E.q, (σ x).val⟫_ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), swirlAt E x t σ ∈ covered E := by
  have h (v : SpinSpace N) (hv : 0 < ⟪v, (σ x).val⟫_ℝ) :
      ∀ᶠ t in 𝓝 (0:ℝ), 0 < ⟪v, (swirlAt E x t σ x).val⟫_ℝ := by
    have hc : Continuous fun t : ℝ => ⟪v, (swirlAt E x t σ x).val⟫_ℝ :=
      continuous_const.inner (continuous_subtypeVal.comp
        ((continuous_apply x).comp (continuous_turn E x σ)))
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    change 0 < ⟪v, (swirlAt E x 0 σ x).val⟫_ℝ
    rwa [Local.swirlAt_zero]
  filter_upwards [h E.p hp, h E.q hq] with t h1 h2 y
  by_cases hy : y = x
  · subst hy
    exact ⟨h1.le, h2.le⟩
  · rw [swirlAt_of_ne hy]
    exact hσ y

/-- The derivative of a smooth function of the environment under the rotation. -/
theorem hasDerivAt_cover (hG : IsSmooth E S G D) (hp : ⟪E.p, (σ x).val⟫_ℝ ≠ 0)
    (hq : ⟪E.q, (σ x).val⟫_ℝ ≠ 0) :
    HasDerivAt (fun t => G (cover E (swirlAt E x t σ))) (side E x σ * D x (cover E σ)) 0 := by
  let c := side E x σ
  have hp' : 0 < ⟪E.p, (cover E σ x).val⟫_ℝ := (abs_pos.mpr hp).trans_eq (p_fold E _).symm
  have hq' : 0 < ⟪E.q, (cover E σ x).val⟫_ℝ := (abs_pos.mpr hq).trans_eq (q_fold E _).symm
  have h1 : HasDerivAt (fun t : ℝ => c * t) c 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul c
  have h2 : HasDerivAt (fun t => G (swirlAt E x t (cover E σ))) (D x (cover E σ)) (c * 0) := by
    rw [mul_zero]
    exact hG.deriv x _ (cover_mem E σ) hp' hq'
  have h3 : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 0) := by
    simpa using h1.continuousAt.tendsto
  refine ((h2.comp (0:ℝ) h1).congr_deriv (mul_comm _ _)).congr_of_eventuallyEq ?_
  filter_upwards [h3.eventually (eventually_covered (cover_mem E σ) hp' hq')] with t ht
  rw [cover_swirlAt, cover_of_mem ht]
  rfl

/-- A derivative at one angle from the derivative at the rotated configuration. -/
theorem hasDerivAt_turn {F : SpinConfiguration N → ℝ} {d t : ℝ}
    (h : HasDerivAt (fun s => F (swirlAt E x s (swirlAt E x t σ))) d 0) :
    HasDerivAt (fun s => F (swirlAt E x s σ)) d t := by
  simp only [swirlAt_add] at h
  rw [← sub_self t] at h
  have h1 := h.comp_sub_const t t
  simpa only [sub_add_cancel] using h1

/-- The zeros of a combination of cosine and sine. -/
theorem countable_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    {t : ℝ | a * Real.cos t + b * Real.sin t = 0}.Countable := by
  rcases Set.eq_empty_or_nonempty {t : ℝ | a * Real.cos t + b * Real.sin t = 0} with h | ⟨s, hs⟩
  · rw [h]
    exact Set.countable_empty
  refine (Set.countable_range fun n : ℤ => s + n * Real.pi).mono fun t ht => ?_
  have h1 : a * Real.sin (t - s) = 0 := by
    rw [Real.sin_sub]
    have hs' : a * Real.cos s + b * Real.sin s = 0 := hs
    have ht' : a * Real.cos t + b * Real.sin t = 0 := ht
    linear_combination Real.sin t * hs' - Real.sin s * ht'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left ha)
  exact ⟨n, by linarith⟩

/-- A bound for the derivative outside a countable set. -/
theorem abs_sub_le_of_countable {f f' : ℝ → ℝ} {Z : Set ℝ} (hZ : Z.Countable) (hf : Continuous f)
    (hd : ∀ t ∉ Z, HasDerivAt f (f' t) t) (hm : Measurable f') (hC : ∀ t, |f' t| ≤ C) (s t : ℝ) :
    |f s - f t| ≤ C * |s - t| := by
  have hi : IntervalIntegrable f' volume t s :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ => C) volume t s).mono_fun
      hm.aestronglyMeasurable (.of_forall fun r => (hC r).trans (le_abs_self C))
  rw [← integral_eq_of_hasDerivAt_off_countable f f' hZ hf.continuousOn
    (fun r hr => hd r hr.2) hi]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := f') (C := C) fun r _ => hC r

theorem measurable_side (E : Axes N) (x : Site) : Measurable (side E x) := by
  have h (u : Spin N) : Measurable fun σ => sign (Frozen.signs u σ x) := by
    have hs : MeasurableSet {σ : SpinConfiguration N | 0 ≤ ⟪u.val, (σ x).val⟫_ℝ} :=
      measurableSet_le measurable_const (continuous_coordinate_at u.val x).measurable
    exact (measurable_of_countable sign).comp (measurable_to_bool (by
      convert hs using 1
      ext σ
      exact decide_eq_true_iff))
  exact (h _).mul (h _)

/-- A smooth function of the environment is Lipschitz along the rotation. -/
theorem abs_cover_sub_le (hG : IsSmooth E S G D) (hC : ∀ σ, |D x (cover E σ)| ≤ C)
    (hp : ⟪E.p, (σ x).val⟫_ℝ ≠ 0) (hq : ⟪E.q, (σ x).val⟫_ℝ ≠ 0) (s t : ℝ) :
    |G (cover E (swirlAt E x s σ)) - G (cover E (swirlAt E x t σ))| ≤ C * |s - t| := by
  let p := ⟪E.p, (σ x).val⟫_ℝ
  let q := ⟪E.q, (σ x).val⟫_ℝ
  have hc := continuous_turn E x σ
  refine abs_sub_le_of_countable (f := fun t => G (cover E (swirlAt E x t σ)))
    (f' := fun t => side E x (swirlAt E x t σ) * D x (cover E (swirlAt E x t σ)))
    ((countable_zero hp (-q)).union (countable_zero hq p))
    ((continuous_comp_cover hG.continuous).comp hc) (fun r hr => ?_)
    (((measurable_side E x).comp hc.measurable).mul
      ((continuous_comp_cover (hG.continuous_deriv x)).comp hc).measurable) (fun r => ?_) s t
  · refine hasDerivAt_turn (F := fun σ => G (cover E σ)) (hasDerivAt_cover hG ?_ ?_)
    · refine fun h => hr (Or.inl ?_)
      rw [swirlAt_self, p_swirl] at h
      change p * Real.cos r + -q * Real.sin r = 0
      linarith
    · refine fun h => hr (Or.inr ?_)
      rw [swirlAt_self, q_swirl] at h
      change q * Real.cos r + p * Real.sin r = 0
      linarith
  · rw [abs_mul, abs_side, one_mul]
    exact hC _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
