module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Cutoff
public import Mathlib.Analysis.Calculus.MeanValue

/-! The part of a compact test in a thin layer around the plane `x 0 = 0` has small
square norm. If the test is odd, it vanishes on the plane, and the same holds for
the gradient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Compact grad dot)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped ContDiff Topology

variable {φ : ℝ → ℝ} {g : RealTest}

/-- The product of a vector test and a function of the normal coordinate. -/
def cutField (φ : ℝ → ℝ) (u : Fin 3 → RealTest) : Fin 3 → RealTest := fun i => cut φ (u i)

theorem compact_cutField (φ : ℝ → ℝ) {u : Fin 3 → RealTest} (hu : Compact u) :
    Compact (cutField φ u) := fun i => compact_cut φ (hu i)

theorem exists_bound_test (hg : HasCompactSupport (⇑g)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M := by
  obtain ⟨M, hM⟩ := hg.exists_bound_of_continuous g.continuous
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

theorem test_zero {x : Point 2} (hx : x ∉ tsupport (⇑g)) : g x = 0 := image_eq_zero_of_notMem_tsupport hx

theorem tendsto_strip (hg : HasCompactSupport (⇑g)) :
    Tendsto (fun ε => ∫ x, cut (strip ε) g x * cut (strip ε) g x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, -, hM⟩ := exists_bound_test hg
  have h (ε : ℝ) (x : Point 2) := cut_apply (contDiff_strip ε) hg x
  refine tendsto_layer (M := M) (K := tsupport g) hg.isCompact (fun ε => (cut (strip ε) g).continuous)
    (fun ε hε x => ?_) (fun ε x hx => ?_) fun ε hε x hx => ?_
  · have h1 := strip_mem hε (x 0)
    rw [h, abs_mul, abs_of_nonneg h1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans (hM x)
  · rw [h, test_zero hx, mul_zero]
  · rw [h, strip_zero hε hx.le, zero_mul]

theorem tendsto_dot_strip {u : Fin 3 → RealTest} (hu : Compact u) :
    Tendsto (fun ε => dot (cutField (strip ε) u) (cutField (strip ε) u)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => tendsto_strip (hu i)
  rwa [Finset.sum_const_zero] at h

/-- An odd test is bounded by the distance from the plane. -/
theorem exists_odd_le (hg : HasCompactSupport (⇑g)) (ho : mirrorTest g = -g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Point 2, |g x| ≤ L * |x 0| := by
  obtain ⟨L, hL⟩ := (hg.fderiv ℝ).exists_bound_of_continuous
    ((g.smooth 1).continuous_fderiv one_ne_zero)
  have h0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨L, h0, fun x => ?_⟩
  have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (x := back x) (y := x)
    (fun y _ => (g.smooth 1).differentiable one_ne_zero y) (fun y _ => hL y) trivial trivial
  have h2 : g (back x) = -g x := by
    rw [← mirrorTest_apply, ho]
    rfl
  have h3 : ‖x - back x‖ ≤ 2 * |x 0| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Pi.sub_apply, back_apply, turnSign, Real.norm_eq_abs]
    split_ifs with h
    · subst h
      rw [show x 0 - -1 * x 0 = 2 * x 0 by ring, abs_mul, abs_two]
    · rw [one_mul, sub_self, abs_zero]
      positivity
  rw [h2, sub_neg_eq_add, Real.norm_eq_abs, ← two_mul, abs_mul, abs_two] at h1
  nlinarith [mul_le_mul_of_nonneg_left h3 h0]

/-- The gradient of an odd test in a thin layer has small square norm. -/
theorem tendsto_grad_strip (hg : HasCompactSupport (⇑g)) (ho : mirrorTest g = -g) :
    Tendsto (fun ε => dot (grad (cut (strip ε) g)) (grad (cut (strip ε) g))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L, hL0, hL⟩ := exists_odd_le hg ho
  obtain ⟨C, hC0, hC⟩ := exists_deriv_strip_le
  have key (i : Fin 3) : Tendsto (fun ε => ∫ x, axisDerivative i (cut (strip ε) g) x *
      axisDerivative i (cut (strip ε) g) x) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨M, hM0, hM⟩ := exists_bound_test (Joint.compact_axisDerivative i hg)
    have h (ε : ℝ) (x : Point 2) := axisDerivative_cut (contDiff_strip ε) hg i x
    refine tendsto_layer (M := M + C * L) (K := tsupport g) hg.isCompact
      (fun ε => (axisDerivative i (cut (strip ε) g)).continuous)
      (fun ε hε x => ?_) (fun ε x hx => ?_) fun ε hε x hx => ?_
    · have h1 := strip_mem hε (x 0)
      rw [h]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg h1.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans (hM x)
      · split_ifs
        · rw [abs_mul]
          refine (mul_le_mul_of_nonneg_left (hL x) (abs_nonneg _)).trans ?_
          have h2 := hC ε hε (x 0)
          rw [abs_mul] at h2
          nlinarith [mul_le_mul_of_nonneg_right h2 hL0]
        · rw [abs_zero]
          positivity
    · have h1 : x ∉ tsupport (⇑(axisDerivative i g)) := fun hn =>
        hx (Joint.tsupport_axisDerivative_subset i g hn)
      rw [h, test_zero hx, test_zero h1]
      simp
    · rw [h, strip_zero hε hx.le, deriv_strip_zero hε hx]
      simp
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => key i
  rwa [Finset.sum_const_zero] at h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
