module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Loss
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Boundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Input
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ContinuousLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianScale
import Mathlib.Tactic.Linarith

/-! Under quadratic growth of the susceptibility the box normalization of the field
is a bounded multiple of the infrared one. The full Gaussian limit of the infrared
field has a positive coefficient, and the one-step loss vanishes along all dyadic
radii, plateau/drift.md, 全部充分大的半径可用. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair CommonAmplitude IsNewtonField fluctuation)
open Combine (Quadratic)
open Flat (mesh factor reading wide loss)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The variance of a window in infrared units. -/
def variance (ν : ProbabilityMeasure (SpinConfiguration N)) (f : RealTest) (n : ℕ) : ℝ :=
  ∫ σ, (fluctuation 0 (inverseMesh (mesh n)) σ (componentTest 0 f)) ^ 2 ∂ν.toMeasure

theorem reading_eq (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (f : RealTest) (n : ℕ) :
    reading hg f n = factor hg n ^ 2 * variance ν f n := by
  rw [reading, variance, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => mul_pow (factor hg n)
    (fluctuation 0 (inverseMesh (mesh n)) σ (componentTest 0 f)) 2)

theorem factor_sq (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (n : ℕ) :
    factor hg n ^ 2 = ((2 ^ n : ℕ) : ℝ) ^ 2 / susceptibility ν (2 ^ n) := by
  have h := Flat.factor_div hg n
  rw [Flat.inverseMesh_mesh, div_eq_iff (by positivity)] at h
  rw [h, mul_pow, inv_pow, Real.sq_sqrt (susceptibility_pos hg _).le]
  push_cast
  ring

theorem factor_sq_le (hg : ∀ x, 0 ≤ spinTwoPoint ν x) {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ 2 ≤ susceptibility ν n) (n : ℕ) :
    factor hg n ^ 2 ≤ c⁻¹ := by
  rw [factor_sq, div_le_iff₀ (susceptibility_pos hg _), ← div_eq_inv_mul, le_div_iff₀' hc]
  exact h (2 ^ n) (by positivity)

/-- The full Gaussian limit in infrared units, with a positive coefficient. -/
theorem exists_gaussian (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hq : Quadratic ν) :
    ∃ (B : LinearMap.BilinForm ℝ (SpinSpace N)) (μ : FieldLaw N),
      CommonAmplitude ν B ∧ IsNewtonField B μ ∧
      HasFieldLimit atTop (fun r => ν.map (fluctuation (magnetization ν) r)) μ ∧
      0 < B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ∧
      0 < newtonPair plateau plateau ∧ ∀ f : RealTest, Tendsto (variance ν f) atTop
        (𝓝 (B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) * newtonPair f f)) := by
  obtain ⟨hi, h₀, -⟩ := Flat.boundary_input hN h
  have hg := hi.positive.twoPoint_nonneg
  obtain ⟨c, hc, hq⟩ := hq
  obtain ⟨B, μ, hB, hμ, hl⟩ := OrderedPhase.exists_gaussian_limit_of_two_le hN h.pos
    (ergodic_of_pure h.stationary h.pure)
  have hm : Tendsto (fun n => inverseMesh (mesh n)) atTop atTop := by
    refine tendsto_Ioi_atTop.mpr ?_
    simp only [Flat.inverseMesh_mesh]
    exact tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hl' : HasFieldLimit atTop (fun n => ν.map
      (fluctuation (magnetization ν) (inverseMesh (mesh n)))) μ :=
    ⟨hl.1.comp hm, fun n f => ⟨(hl.2 n f).1, fun _ => (hl.2 n f).2.1 _, (hl.2 n f).2.2.comp hm⟩⟩
  let e : SpinSpace N := EuclideanSpace.single 0 1
  have ht (f : RealTest) : Tendsto (variance ν f) atTop (𝓝 (B e e * newtonPair f f)) := by
    have h₁ := (hl'.2 2 fun _ => OrderedPhase.directionTest e f).2.2
    have h₂ := hB.limit hm hl' e e f f
    rw [← h₂]
    refine (h₁.congr fun n => ?_).trans_eq ?_
    · rw [mixedMoment, h₀, ProbabilityMeasure.toMeasure_map,
        integral_map (OrderedPhase.continuous_fluctuation 0 _).measurable.aemeasurable]
      · simp only [Fin.prod_const]
        rfl
      · simp only [Fin.prod_const]
        exact ((continuous_eval_const (OrderedPhase.directionTest e f)).pow 2).aestronglyMeasurable
    · simp only [mixedMoment, Fin.prod_univ_two]
  have hpos : 0 < B e e * newtonPair plateau plateau := by
    refine (by positivity : 0 < c / N).trans_le (ge_of_tendsto' (ht plateau) fun n => ?_)
    have h₁ := Flat.reading_lower hi n
    have h₂ : 0 ≤ variance ν plateau n := integral_nonneg fun _ => sq_nonneg _
    rw [reading_eq] at h₁
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_right (factor_sq_le hg hc hq n) h₂)
    rw [← div_eq_inv_mul, le_div_iff₀ hc] at h₃
    exact (by ring : c / (N : ℝ) = 1 / N * c).trans_le h₃
  have hn : 0 ≤ newtonPair plateau plateau := integral_nonneg fun p =>
    div_nonneg (mul_nonneg (plateau_nonneg _) (plateau_nonneg _)) (by positivity)
  have hA := pos_of_mul_pos_left hpos hn
  exact ⟨B, μ, hB, hμ, hl, hA, pos_of_mul_pos_right hpos hA.le, ht⟩

/-- The full limit of the variances in infrared units, with one positive coefficient. -/
theorem exists_coefficient (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hq : Quadratic ν) :
    ∃ A : ℝ, 0 < A ∧ 0 < newtonPair plateau plateau ∧ ∀ f : RealTest,
      Tendsto (variance ν f) atTop (𝓝 (A * newtonPair f f)) := by
  obtain ⟨_, _, -, -, -, hA, hp, ht⟩ := exists_gaussian hN h hq
  exact ⟨_, hA, hp, ht⟩

theorem newtonPair_wide : newtonPair wide wide = 32 * newtonPair plateau plateau := by
  have he : wide = OrderedPhase.Flat.scaledWindow plateau 0 two_pos := by
    ext x
    rw [Flat.wide_apply, OrderedPhase.Flat.scaledWindow_apply, sub_zero, one_div]
  rw [he, OrderedPhase.Flat.newtonPair_scaledWindow]
  norm_num

/-- No loss is left at late dyadic radii. -/
theorem loss_step_tendsto (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hq : Quadratic ν) :
    Tendsto (fun n => loss (fun x => (h.point x).1) (n + 1) - loss (fun x => (h.point x).1) n)
      atTop (𝓝 0) := by
  obtain ⟨hi, -, -⟩ := Flat.boundary_input hN h
  have hg := hi.positive.twoPoint_nonneg
  obtain ⟨A, hA, hp, ht⟩ := exists_coefficient hN h hq
  have hP : 0 < A * newtonPair plateau plateau := mul_pos hA hp
  have hW : A * newtonPair wide wide = 2 ^ 5 * (A * newtonPair plateau plateau) := by
    rw [newtonPair_wide]
    ring
  have h₁ := (ht plateau).logb (b := 2) hP.ne'
  have h₂ := (ht wide).logb (b := 2) (by rw [hW]; positivity)
  have h₃ := (h₁.const_add 5).sub h₂
  rw [hW, Real.logb_mul (by positivity) hP.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h₃
  norm_num at h₃
  refine h₃.congr fun n => ?_
  have hv := Flat.reading_pos hi n
  have hw : 0 < reading hg wide n := by
    rw [Flat.reading_wide]
    have h₀ (k : ℕ) := susceptibility_pos hg (2 ^ k)
    exact mul_pos (mul_pos (by norm_num) (div_pos (h₀ _) (h₀ _))) (Flat.reading_pos hi _)
  rw [reading_eq] at hv hw
  have hf : 0 < factor hg n ^ 2 := by
    rw [factor_sq]
    exact div_pos (by positivity) (susceptibility_pos hg _)
  rw [Flat.loss_step hi, reading_eq, reading_eq,
    Real.logb_mul hf.ne' (pos_of_mul_pos_right hv hf.le).ne',
    Real.logb_mul hf.ne' (pos_of_mul_pos_right hw hf.le).ne']
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame
end
