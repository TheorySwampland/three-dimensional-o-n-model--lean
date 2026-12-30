module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! The two real component variances control the mean deviation
of a characteristic phase. This deviation is a test in the unit
interval for both the vacuum and the charged law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ℕ → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {M : FieldLaw 2} {t : ℝ}
    {v : SpinTest 2} {w : ℕ → SpinTest 2}

theorem deviation_le (g : SpinTest 2) (ω : Field 2) :
    ‖Window.exponential g ω - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [show ‖Window.exponential g ω‖ = 1 from Complex.norm_exp_ofReal_mul_I _,norm_one]
  norm_num

def deviation (g : SpinTest 2) : Field 2 →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun ω => ‖Window.exponential g ω - 1‖ / 2)
    (((Window.exponential g).continuous.sub continuous_const).norm.div_const _)
    1 fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_le_one (by norm_num : (0:ℝ) < 2)).mpr (deviation_le g ω)

theorem deviation_valid (g : SpinTest 2) (ω : Field 2) : deviation g ω ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (norm_nonneg _) two_pos.le,
    (div_le_one (by norm_num : (0:ℝ) < 2)).mpr (deviation_le g ω)⟩

def entry (g : SpinTest 2) (k : Fin (2 : ℕ+)) (ω : Field 2) : ℝ :=
  ω (componentTest (N := 2) k (projectTest (N := 2) k g))

private theorem pointwise (g : SpinTest 2) (ω : Field 2) {ε : ℝ} (hε : 0 < ε) :
    ε * deviation g ω ≤ (entry g 0 ω)^2 + (entry g 1 ω)^2 + ε^2/2 := by
  have hz : ‖Window.exponential g ω - 1‖ ≤ |entry g 0 ω| + |entry g 1 ω| := by
    have he : ω g = entry g 0 ω + entry g 1 ω := by
      have ht := congrArg ω (sum_component_project g)
      let a (i : Fin 2) := componentTest (N := 2) i (projectTest (N := 2) i g)
      change ω (∑ i : Fin 2, a i) = ω g at ht
      rw [Fin.sum_univ_two,map_add] at ht
      exact ht.symm
    change ‖Complex.exp ((ω g:ℂ) * Complex.I) - 1‖ ≤ _
    rw [mul_comm]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,he]
    exact abs_add_le ..
  have hu (x : ℝ) : ε * |x| ≤ x^2 + ε^2/4 := by
    have ht := sq_nonneg (|x| - ε/2)
    rw [sub_sq,sq_abs] at ht
    linarith
  change ε * (‖Window.exponential g ω - 1‖ / 2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hz hε.le,hu (entry g 0 ω),hu (entry g 1 ω),
    sq_nonneg (entry g 0 ω),sq_nonneg (entry g 1 ω),sq_nonneg ε]

private theorem estimate (g : SpinTest 2) (h : FirstZero.RegularLaw M) {ε : ℝ} (hε : 0 < ε) :
    ε * (∫ ω, deviation g ω ∂M.toMeasure) ≤
      (∫ ω, (entry g 0 ω)^2 ∂M.toMeasure) + (∫ ω, (entry g 1 ω)^2 ∂M.toMeasure) + ε^2/2 := by
  have hi (k : Fin (2 : ℕ+)) : Integrable (fun ω => (entry g k ω)^2) M.toMeasure := by
    simp only [entry,sq]
    exact h.products.pair _ _
  have hc : Integrable (deviation g) M.toMeasure :=
    BoundedContinuousFunction.integrable M.toMeasure (deviation g)
  have h₁ : Integrable (fun ω => (entry g 0 ω)^2 + (entry g 1 ω)^2) M.toMeasure :=
    (hi 0).add (hi 1)
  have h₂ : Integrable (fun ω => (entry g 0 ω)^2 + (entry g 1 ω)^2 + ε^2/2) M.toMeasure :=
    h₁.add (integrable_const _)
  rw [← integral_const_mul]
  refine (integral_mono (hc.const_mul ε) h₂ fun ω => pointwise g ω hε).trans_eq ?_
  rw [integral_add h₁ (integrable_const _),integral_add (hi 0) (hi 1),
    integral_const,probReal_univ,one_smul]

theorem Thin.deviation_zero (h : Thin v w) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hM : M ∈ clusterLaws ν S p) :
    Tendsto (fun n => ∫ ω, deviation (w n) ω ∂M.toMeasure) atTop (𝓝 0) := by
  have ht := (h.variance hν hS hp hM 0).add (h.variance hν hS hp hM 1)
  rw [zero_add] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_lt_const (by positivity : 0 < ε^2/2)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun ω => (deviation_valid _ ω).1)]
  apply lt_of_mul_lt_mul_left _ hε.le
  refine (estimate (w n) (FirstZero.cluster_regular hν hS hp hM) hε).trans_lt ?_
  unfold entry
  linarith only [hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
