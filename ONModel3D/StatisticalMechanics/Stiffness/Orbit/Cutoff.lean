module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Mirror
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Smooth cutoffs in the coordinate normal to the plane `x 0 = 0`. The part of a
compact test in a thin layer around the plane has small square norm. If the test
is odd, the same holds for its gradient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Compact grad div dot)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped ContDiff Topology

theorem contDiff_normal : ContDiff ℝ ∞ fun x : Point 2 => x 0 := by fun_prop

/-- The product of a compact test and a smooth function of the normal coordinate. -/
def cut (φ : ℝ → ℝ) (g : RealTest) : RealTest :=
  open Classical in if h : ContDiff ℝ ∞ φ ∧ HasCompactSupport (⇑g) then
    HasCompactSupport.toSchwartzMap (f := fun x : Point 2 => φ (x 0) * g x) h.2.mul_left
      ((h.1.comp contDiff_normal).mul (g.smooth ⊤))
  else 0

variable {φ : ℝ → ℝ} {g : RealTest}

theorem cut_apply (hφ : ContDiff ℝ ∞ φ) (hg : HasCompactSupport (⇑g)) (x : Point 2) :
    cut φ g x = φ (x 0) * g x := by
  rw [cut, dite_eq_left ⟨hφ, hg⟩]
  rfl

theorem compact_cut (φ : ℝ → ℝ) (hg : HasCompactSupport (⇑g)) : HasCompactSupport (⇑(cut φ g)) := by
  by_cases h : ContDiff ℝ ∞ φ
  · have he : ⇑(cut φ g) = fun x : Point 2 => φ (x 0) * g x := funext (cut_apply h hg)
    rw [he]
    exact hg.mul_left
  · rw [cut, dite_eq_right fun hn => h hn.1]
    exact HasCompactSupport.zero

theorem axisDerivative_cut (hφ : ContDiff ℝ ∞ φ) (hg : HasCompactSupport (⇑g)) (i : Fin 3)
    (x : Point 2) : axisDerivative i (cut φ g) x =
      φ (x 0) * axisDerivative i g x + if i = 0 then deriv φ (x 0) * g x else 0 := by
  change fderiv ℝ (⇑(cut φ g)) x (Pi.single i 1) = φ (x 0) * fderiv ℝ g x (Pi.single i 1) + _
  rw [show ⇑(cut φ g) = fun y : Point 2 => φ (y 0) * g y from funext (cut_apply hφ hg)]
  have h1 : HasFDerivAt (fun y : Point 2 => φ (y 0))
      (deriv φ (x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
    ((hφ.differentiable (by simp)) (x 0)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply 0 x)
  have h2 : HasFDerivAt (⇑g) (fderiv ℝ g x) x :=
    ((g.smooth 1).differentiable one_ne_zero x).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Point 2 => φ (y 0) * g y) _ x := h1.mul h2
  rw [h3.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : i = 0
  · subst h
    simp only [ite_true]
    ring
  · simp [h, Ne.symm h]

/-- A smooth step which is one below `-2ε` and zero above `-ε`. -/
def below (ε t : ℝ) : ℝ := Real.smoothTransition (-t / ε - 1)

/-- The complement of the steps on both sides of the plane. -/
def strip (ε t : ℝ) : ℝ := 1 - below ε t - below ε (-t)

theorem contDiff_below (ε : ℝ) : ContDiff ℝ ∞ (below ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_neg.div_const ε).sub contDiff_const)

theorem contDiff_strip (ε : ℝ) : ContDiff ℝ ∞ (strip ε) :=
  (contDiff_const.sub (contDiff_below ε)).sub ((contDiff_below ε).comp contDiff_neg)

variable {ε t : ℝ}

theorem below_nonneg (ε t : ℝ) : 0 ≤ below ε t := Real.smoothTransition.nonneg _

theorem below_le_one (ε t : ℝ) : below ε t ≤ 1 := Real.smoothTransition.le_one _

theorem below_one (hε : 0 < ε) (h : t ≤ -(2 * ε)) : below ε t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_sub_iff_add_le, le_div_iff₀ hε]
  linarith

theorem below_zero (hε : 0 < ε) (h : -ε ≤ t) : below ε t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, div_le_iff₀ hε]
  linarith

theorem strip_neg (ε t : ℝ) : strip ε (-t) = strip ε t := by
  unfold strip
  rw [neg_neg]
  ring

theorem strip_mem (hε : 0 < ε) (t : ℝ) : 0 ≤ strip ε t ∧ strip ε t ≤ 1 := by
  have h1 := below_nonneg ε t
  have h2 := below_nonneg ε (-t)
  have h3 := below_le_one ε t
  have h4 := below_le_one ε (-t)
  unfold strip
  rcases le_total 0 t with h | h
  · rw [below_zero hε (by linarith : -ε ≤ t)]
    constructor <;> linarith
  · rw [below_zero hε (by linarith : -ε ≤ -t)]
    constructor <;> linarith

theorem strip_zero (hε : 0 < ε) (h : 2 * ε ≤ |t|) : strip ε t = 0 := by
  unfold strip
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    rw [below_zero hε (by linarith), below_one hε (by linarith)]
    ring
  · rw [abs_of_nonpos h0] at h
    rw [below_one hε (by linarith), below_zero hε (by linarith)]
    ring

theorem strip_one (hε : 0 < ε) (h : |t| ≤ ε) : strip ε t = 1 := by
  have h1 := abs_le.mp h
  unfold strip
  rw [below_zero hε h1.1, below_zero hε (by linarith)]
  ring

theorem deriv_strip_zero (hε : 0 < ε) (ht : 2 * ε < |t|) : deriv (strip ε) t = 0 := by
  refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0:ℝ)) ?_).trans (deriv_const t 0)
  filter_upwards [(continuous_abs.tendsto t).eventually (lt_mem_nhds ht)] with s hs
  exact strip_zero hε hs.le

/-- The slope of the step has the size of the inverse width. -/
theorem exists_deriv_strip_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ t, |deriv (strip ε) t * t| ≤ C := by
  let S := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hd : Differentiable ℝ S := hS.differentiable (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hS.continuous_deriv (by simp)).continuousOn
  have hB (x : ℝ) : |deriv S x| ≤ max C 0 := by
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · exact (hC x hx).trans (le_max_left _ _)
    · have h0 : deriv S x = 0 := by
        rcases lt_or_ge x 0 with h | h
        · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0:ℝ)) ?_).trans (deriv_const x 0)
          filter_upwards [Iio_mem_nhds h] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        · have h' : 1 < x := by
            by_contra hn
            exact hx ⟨h, not_lt.mp hn⟩
          refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (1:ℝ)) ?_).trans (deriv_const x 1)
          filter_upwards [Ioi_mem_nhds h'] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [h0, abs_zero]
      exact le_max_right _ _
  refine ⟨4 * max C 0, by positivity, fun ε hε t => ?_⟩
  have h1 (s : ℝ) : HasDerivAt (below ε) (deriv S (-s / ε - 1) * (-1 / ε)) s :=
    (hd _).hasDerivAt.comp s (((hasDerivAt_id s).neg.div_const ε).sub_const 1)
  have h2 : HasDerivAt (strip ε) (-(deriv S (-t / ε - 1) * (-1 / ε)) -
      deriv S (- -t / ε - 1) * (-1 / ε) * -1) t := by
    have h3 := ((hasDerivAt_const t (1:ℝ)).sub (h1 t)).sub ((h1 (-t)).comp t (hasDerivAt_neg t))
    rw [zero_sub] at h3
    exact h3
  by_cases ht : 2 * ε < |t|
  · rw [deriv_strip_zero hε ht, zero_mul, abs_zero]
    positivity
  · rw [h2.deriv]
    have h3 := hB (-t / ε - 1)
    have h4 := hB (- -t / ε - 1)
    have h5 : -(deriv S (-t / ε - 1) * (-1 / ε)) - deriv S (- -t / ε - 1) * (-1 / ε) * -1 =
        (deriv S (-t / ε - 1) - deriv S (- -t / ε - 1)) / ε := by ring
    have h6 : |deriv S (-t / ε - 1) - deriv S (- -t / ε - 1)| ≤ 2 * max C 0 :=
      (abs_sub _ _).trans (by linarith)
    rw [h5, div_mul_eq_mul_div, abs_div, abs_mul, abs_of_pos hε, div_le_iff₀ hε]
    refine (mul_le_mul h6 (not_lt.mp ht) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

/-- Bounded functions in a thin layer have small square norm. -/
theorem tendsto_layer {F : ℝ → Point 2 → ℝ} {M : ℝ} {K : Set (Point 2)} (hK : IsCompact K)
    (hF : ∀ ε, Continuous (F ε)) (hM : ∀ ε, 0 < ε → ∀ x, |F ε x| ≤ M)
    (hs : ∀ ε x, x ∉ K → F ε x = 0) (h0 : ∀ ε, 0 < ε → ∀ x : Point 2, 2 * ε < |x 0| → F ε x = 0) :
    Tendsto (fun ε => ∫ x, F ε x * F ε x) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Point 2)))
    (l := 𝓝[>] (0:ℝ)) (F := fun ε x => F ε x * F ε x) (f := fun _ => 0) (K.indicator fun _ => M ^ 2)
    (.of_forall fun ε => ((hF ε).mul (hF ε)).aestronglyMeasurable) ?_ ?_ ?_
  · simpa using h
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, ← sq, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM ε hε x) 2
    · simp [hs ε x hx, hx]
  · exact (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)
  · have hn : ∀ᵐ x : Point 2, x 0 ≠ 0 := Measure.ae_eval_ne (μ := fun _ : Fin 3 => volume) 0 0
    filter_upwards [hn] with x hx
    refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < |x 0| / 2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, h1] with ε hε h2
    rw [h0 ε hε x (by linarith), mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
