module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Covariance of two exponentials

For two bounded functions under a probability law, the covariance of
their exponentials is controlled by the covariances of the functions
under the laws tilted by both. The bound is linear in the tilted
covariances, up to a small multiple of one exponential moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Cumulant

open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]

/-- Bounded measurable functions. -/
def Tame (F : Ω → ℝ) : Prop := Measurable F ∧ ∃ c, ∀ ω, |F ω| ≤ c

omit [IsProbabilityMeasure ρ] in
theorem Tame.mul {F G : Ω → ℝ} (hF : Tame F) (hG : Tame G) : Tame fun ω => F ω * G ω := by
  obtain ⟨hf, c, hc⟩ := hF
  obtain ⟨hg, d, hd⟩ := hG
  exact ⟨hf.mul hg, c * d, fun ω => by
    rw [abs_mul]
    exact mul_le_mul (hc ω) (hd ω) (abs_nonneg _) ((abs_nonneg _).trans (hc ω))⟩

theorem Tame.exp {F : Ω → ℝ} (hF : Tame F) (u : ℝ) : Tame fun ω => Real.exp (u * F ω) := by
  obtain ⟨hf, c, hc⟩ := hF
  refine ⟨(hf.const_mul u).exp, Real.exp (|u| * c), fun ω => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc ω) (abs_nonneg _)

variable {ρ} in
theorem Tame.integrable {F : Ω → ℝ} (hF : Tame F) : Integrable F ρ := by
  obtain ⟨hf, c, hc⟩ := hF
  exact Integrable.of_bound hf.aestronglyMeasurable c (.of_forall hc)

/-- Differentiate an exponential weight. -/
theorem derivative {F K : Ω → ℝ} (hF : Tame F) (hK : Tame K) (v : ℝ) :
    HasDerivAt (fun v => ∫ ω, F ω * Real.exp (v * K ω) ∂ρ)
      (∫ ω, F ω * K ω * Real.exp (v * K ω) ∂ρ) v := by
  obtain ⟨c, hc⟩ := hF.2
  obtain ⟨d, hd⟩ := hK.2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball v 1)
    (F := fun x ω => F ω * Real.exp (x * K ω))
    (F' := fun x ω => F ω * K ω * Real.exp (x * K ω))
    (bound := fun _ => c * d * Real.exp ((|v| + 1) * d)) (Metric.ball_mem_nhds v one_pos)
    (.of_forall fun x => (hF.mul (hK.exp x)).1.aestronglyMeasurable)
    (hF.mul (hK.exp v)).integrable
    ((hF.mul hK).mul (hK.exp v)).1.aestronglyMeasurable
    (.of_forall fun ω x hx => ?_) (integrable_const _) (.of_forall fun ω x _ => ?_)).2
  · have h₀ : 0 ≤ d := (abs_nonneg _).trans (hd ω)
    have hx' : |x| ≤ |v| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have := abs_sub_abs_le_abs_sub x v
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (mul_le_mul (hc ω) (hd ω) (abs_nonneg _) ((abs_nonneg _).trans (hc ω)))
      (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)) (Real.exp_pos _).le
      (mul_nonneg ((abs_nonneg _).trans (hc ω)) h₀)
    rw [abs_mul]
    exact mul_le_mul hx' (hd ω) (abs_nonneg _) (by positivity)
  · have h := ((hasDerivAt_id x).mul_const (K ω)).exp.const_mul (F ω)
    simp only [id, one_mul] at h
    exact h.congr_deriv (by ring)

variable (H K : Ω → ℝ)

/-- The integral of a function in both fields. -/
def value (F : Ω → ℝ) (u v : ℝ) : ℝ := ∫ ω, F ω * Real.exp (u * H ω + v * K ω) ∂ρ

/-- The covariance of the two functions in both fields. -/
def tiltedCov (u v : ℝ) : ℝ :=
  value ρ H K (fun ω => H ω * K ω) u v / value ρ H K (fun _ => 1) u v -
    value ρ H K H u v / value ρ H K (fun _ => 1) u v *
      (value ρ H K K u v / value ρ H K (fun _ => 1) u v)

variable {H K} (hH : Tame H) (hK : Tame K)
include hH hK

theorem value_right {F : Ω → ℝ} (hF : Tame F) (u v : ℝ) :
    HasDerivAt (value ρ H K F u) (value ρ H K (fun ω => F ω * K ω) u v) v := by
  have h := derivative ρ (hF.mul (hH.exp u)) hK v
  have h₁ : value ρ H K F u = fun v => ∫ ω, F ω * Real.exp (u * H ω) * Real.exp (v * K ω) ∂ρ := by
    funext v
    exact integral_congr_ae (.of_forall fun ω => by
      change F ω * Real.exp _ = F ω * Real.exp _ * Real.exp _
      rw [Real.exp_add, mul_assoc])
  rw [h₁]
  refine h.congr_deriv (integral_congr_ae (.of_forall fun ω => ?_))
  change F ω * Real.exp _ * K ω * Real.exp _ = F ω * K ω * Real.exp _
  rw [Real.exp_add]
  ring

theorem value_left {F : Ω → ℝ} (hF : Tame F) (u v : ℝ) :
    HasDerivAt (fun u => value ρ H K F u v) (value ρ H K (fun ω => F ω * H ω) u v) u := by
  have h := value_right ρ hK hH hF v u
  have hs (F : Ω → ℝ) (u v : ℝ) : value ρ K H F v u = value ρ H K F u v :=
    integral_congr_ae (.of_forall fun ω => by
      change F ω * Real.exp _ = F ω * Real.exp _
      rw [add_comm])
  simpa only [hs] using! h.congr_of_eventuallyEq (.of_forall fun x => (hs F x v).symm)

theorem value_pos (u v : ℝ) : 0 < value ρ H K (fun _ => 1) u v := by
  have hi : Integrable (fun ω => 1 * Real.exp (u * H ω + v * K ω)) ρ := by
    have h := ((hH.exp u).mul (hK.exp v)).integrable (ρ := ρ)
    simpa only [one_mul, Real.exp_add] using h
  refine (integral_pos_iff_support_of_nonneg (fun ω => by positivity) hi).mpr ?_
  have he : Function.support (fun ω => 1 * Real.exp (u * H ω + v * K ω)) = univ :=
    eq_univ_of_forall fun ω => by
      rw [Function.mem_support, one_mul]
      exact (Real.exp_pos _).ne'
  rw [he, measure_univ]
  exact one_pos

/-- The logarithm of the partition function has the covariance as its mixed derivative. -/
theorem log_eq :
    Real.log (value ρ H K (fun _ => 1) 1 1) - Real.log (value ρ H K (fun _ => 1) 1 0) -
      Real.log (value ρ H K (fun _ => 1) 0 1) + Real.log (value ρ H K (fun _ => 1) 0 0) =
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, tiltedCov ρ H K u v := by
  have h1 : Tame fun _ : Ω => (1 : ℝ) := ⟨measurable_const, 1, fun _ => by simp⟩
  have hHK := hH.mul hK
  let q (u v : ℝ) := value ρ H K H u v / value ρ H K (fun _ => 1) u v
  have hq (u v : ℝ) : HasDerivAt (q u) (tiltedCov ρ H K u v) v := by
    have hd := (value_right ρ hH hK hH u v).div (value_right ρ hH hK h1 u v)
      (value_pos ρ hH hK u v).ne'
    refine hd.congr_deriv ?_
    have := (value_pos ρ hH hK u v).ne'
    simp only [one_mul, tiltedCov]
    field_simp
  have hc (u : ℝ) : Continuous (tiltedCov ρ H K u) := by
    have hv {F : Ω → ℝ} (hF : Tame F) : Continuous (value ρ H K F u) :=
      continuous_iff_continuousAt.mpr fun v => (value_right ρ hH hK hF u v).continuousAt
    have hn := fun v => (value_pos ρ hH hK u v).ne'
    exact ((hv hHK).div (hv h1) hn).sub (((hv hH).div (hv h1) hn).mul ((hv hK).div (hv h1) hn))
  have hl {F : Ω → ℝ} (hF : Tame F) (v : ℝ) : Continuous fun u => value ρ H K F u v :=
    continuous_iff_continuousAt.mpr fun u => (value_left ρ hH hK hF u v).continuousAt
  have hqc (v : ℝ) : Continuous fun u => q u v :=
    (hl hH v).div (hl h1 v) fun u => (value_pos ρ hH hK u v).ne'
  have hin (u : ℝ) : (∫ v in (0 : ℝ)..1, tiltedCov ρ H K u v) = q u 1 - q u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hq u v)
      ((hc u).intervalIntegrable 0 1)
  simp only [hin]
  have hL (v u : ℝ) : HasDerivAt (fun u => Real.log (value ρ H K (fun _ => 1) u v)) (q u v) u := by
    have h := (value_left ρ hH hK h1 u v).log (value_pos ρ hH hK u v).ne'
    simpa only [one_mul] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => Real.log (value ρ H K (fun _ => 1) u 1) -
      Real.log (value ρ H K (fun _ => 1) u 0)) (fun u _ => (hL 1 u).sub (hL 0 u))
    (((hqc 1).sub (hqc 0)).intervalIntegrable 0 1)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Cumulant
end
