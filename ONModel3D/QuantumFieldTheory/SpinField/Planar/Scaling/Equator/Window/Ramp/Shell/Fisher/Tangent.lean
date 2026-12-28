module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Identify
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bound for the positive log likelihood from its supporting
hyperplane. The comparison point is the unshifted noise. Averaging
over the posterior then replaces the signal by its prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics.FixedCenter.Five
open Stress.Fixed.Construction.Posterior.Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K] [TopologicalSpace Ω]
    [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) {S : K → Ω → ℝ}

def ratioAt (S : K → Ω → ℝ) (y : K → ℝ) :=
  Heat.density μ.toMeasure (signal S) 1 y / Heat.pdf 1 0 y

def plus (S : K → Ω → ℝ) (y : K → ℝ) := max (Real.log (ratioAt μ S y)) 0

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem ratioAt_pos (hs : ∀ j, Measurable (S j)) (y : K → ℝ) :
    0 < ratioAt μ S y :=
  div_pos (Heat.density_pos _ (measurable_signal hs) one_pos _) (Heat.pdf_pos one_pos ..)

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem ratioAt_cont (hs : ∀ j, Measurable (S j)) : Continuous (ratioAt μ S) :=
  by
    have hc := (Heat.continuous_pdf (ι := K) 1).comp
      (show Continuous (fun y : K → ℝ => ((0 : K → ℝ),y)) from
        continuous_const.prodMk continuous_id)
    exact (Heat.continuous_density μ.toMeasure (measurable_signal hs) 1).div hc
      (fun y => (Heat.pdf_pos one_pos (0 : K → ℝ) y).ne')

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem plus_cont (hs : ∀ j, Measurable (S j)) : Continuous (plus μ S) :=
  ((ratioAt_cont μ hs).log (fun y => (ratioAt_pos μ hs y).ne')).max continuous_const

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
private theorem tilt (hs : ∀ j, Measurable (S j)) (y z : K → ℝ) :
    (∫ x, Real.exp (∑ j, (z j - y j) * S j x) ∂post μ S y) =
      Real.exp (Real.log (ratioAt μ S z) - Real.log (ratioAt μ S y)) := by
  have h (x : Ω) : Real.exp (∑ j, (z j - y j) * S j x) * Heat.pdf 1 (signal S x) y =
      Heat.pdf 1 (signal S x) z * (Heat.pdf 1 0 y / Heat.pdf 1 0 z) := by
    rw [Bridge.shifted_pdf (signal S x) y, Bridge.shifted_pdf (signal S x) z,
      mul_left_comm, ← Real.exp_add]
    simp only [signal, sub_mul, sum_sub_distrib]
    rw [show (∑ j, z j * S j x) - (∑ j, y j * S j x) +
      ((∑ j, y j * S j x) - (∑ j, S j x^2) / 2) =
      (∑ j, z j * S j x) - (∑ j, S j x^2) / 2 by ring]
    have hz := Heat.pdf_pos one_pos (0 : K → ℝ) z
    field_simp
  rw [post, Heat.integral_post _ (measurable_signal hs) one_pos, Real.exp_sub,
    Real.exp_log (ratioAt_pos μ hs z), Real.exp_log (ratioAt_pos μ hs y)]
  simp_rw [h]
  rw [integral_mul_const]
  change Heat.density μ.toMeasure (signal S) 1 z * _ / _ = _
  unfold ratioAt
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem tangent (hs : ∀ j, Continuous (S j)) (y z : K → ℝ) :
    Real.log (ratioAt μ S y) ≤ Real.log (ratioAt μ S z) +
      ∑ j, (y j - z j) * (∫ x, S j x ∂post μ S y) := by
  have hm := fun i => (hs i).measurable
  have hp := post_probability μ hm y
  have hi (j) : Integrable (fun x => (z j - y j) * S j x) (post μ S y) :=
    ((hs j).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have hh := Dual.jensen (integrable_finsetSum _ (fun j _ => hi j)) (tilt μ hm y z)
  rw [integral_finsetSum _ (fun j _ => hi j)] at hh
  simp only [integral_const_mul] at hh
  simp only [sub_mul,sum_sub_distrib] at hh ⊢
  linarith only [hh]

theorem average_tangent (hs : ∀ j, Continuous (S j)) (y : K → ℝ) :
    plus μ S y ≤ (∫ x, plus μ S (y - signal S x) ∂post μ S y) +
      ∑ j, (∫ x, S j x ∂post μ S y)^2 := by
  have hm := fun i => (hs i).measurable
  have hp := post_probability μ hm y
  let d (j) := ∫ x, S j x ∂post μ S y
  have hi : Integrable (fun x => plus μ S (y - signal S x)) (post μ S y) :=
    ((plus_cont μ hm).comp (continuous_const.sub (continuous_pi hs))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj (j) : Integrable (fun x => S j x * d j) (post μ S y) :=
    ((hs j).integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _
  have hk := integrable_finsetSum univ fun j _ => hj j
  have he (x) : Real.log (ratioAt μ S y) ≤ plus μ S (y - signal S x) +
      ∑ j, S j x * d j := by
    have hh := tangent μ hs y (y - signal S x)
    simp only [Pi.sub_apply, sub_sub_cancel, signal] at hh
    exact hh.trans (add_le_add (le_max_left _ _) le_rfl)
  have hh := integral_mono (integrable_const _) (hi.add hk) he
  simp only [Pi.add_apply] at hh
  rw [integral_const, probReal_univ, one_smul, integral_add hi hk,
    integral_finsetSum _ (fun j _ => hj j)] at hh
  refine max_le ?_ (add_nonneg (integral_nonneg fun _ => le_max_right _ _)
    (sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [d,integral_mul_const,sq] using hh

theorem plus_sq (hs : ∀ j, Continuous (S j)) (y : K → ℝ) :
    plus μ S y ^ 2 ≤ 2 * (∫ x, plus μ S (y - signal S x)^2 ∂post μ S y) +
      2 * Fintype.card K * ∑ j, (∫ x, S j x ∂post μ S y)^4 := by
  have hm := fun i => (hs i).measurable
  have hp := post_probability μ hm y
  let f (x) := plus μ S (y - signal S x)
  have hf : Continuous f := (plus_cont μ hm).comp (continuous_const.sub (continuous_pi hs))
  have hi := ((by decide : Even 2).convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (hf.integrable_of_hasCompactSupport (μ := post μ S y) (.of_compactSpace _))
    ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  let m (j) := ∫ x, S j x ∂post μ S y
  have hk : (∑ j, m j^2)^2 ≤ Fintype.card K * ∑ j, m j^4 := by
    have he (j : K) : (m j^2)^2 = m j^4 := by ring
    refine le_trans (b := Fintype.card K * ∑ j, (m j^2)^2) ?_ ?_
    · simpa using! sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1:ℝ)) (fun j => m j^2)
    exact le_of_eq (congrArg (_ * ·) (sum_congr rfl fun i _ => he i))
  have h₁ : (∫ x, f x ∂post μ S y)^2 ≤ ∫ x, f x^2 ∂post μ S y := hi
  refine (pow_le_pow_left₀ (show 0 ≤ plus μ S y from le_max_right _ _)
    (average_tangent μ hs y) 2).trans ?_
  change ((∫ x, f x ∂post μ S y) + ∑ j, m j ^ 2)^2 ≤
    2 * (∫ x, f x^2 ∂post μ S y) + 2 * Fintype.card K * ∑ j, m j^4
  linarith only [h₁, hk, sq_nonneg ((∫ x, f x ∂post μ S y) - ∑ j, m j^2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
