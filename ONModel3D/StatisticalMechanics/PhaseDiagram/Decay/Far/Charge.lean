module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Model
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod

/-! The part of charge one of a continuous observable, by averaging over the rotations of
the plane of two components, and the bound of its reflected squares by its mean square,
arrival/flux.md, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open MeasureTheory Set
open Duration (Window window)
open Ratio (IsLocal echo sixfold against)
open QuantumFieldTheory.SpinField
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection signedPermutation)
open scoped ComplexConjugate Real

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {U : SpinConfiguration N → ℂ}

/-- The mean square of an observable. -/
def square (ν : ProbabilityMeasure (SpinConfiguration N)) (U : SpinConfiguration N → ℂ) : ℝ :=
  ∫ σ, ‖U σ‖ ^ 2 ∂ν.toMeasure

theorem square_nonneg (U : SpinConfiguration N → ℂ) : 0 ≤ square ν U :=
  integral_nonneg fun _ => sq_nonneg _

theorem mirror_preserving (h : Threshold.BoundaryState β ν) (k : Fin 3) (s : ℤ) :
    MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ (Normal.axis k).mirror s)
      ν.toMeasure ν.toMeasure := by
  set ε : Fin 3 → ℤ := fun l => if l = k then -1 else 1
  have h1 := (Growth.reflected h).1.cubic 1 ε fun l => by
    simp only [ε]; split_ifs <;> simp
  have h2 := h1.comp (h.stationary (Pi.single k s))
  convert h2 using 1
  funext σ x
  simp only [Function.comp_apply]
  congr 1
  rw [Normal.axis_mirror]
  funext l
  by_cases hl : l = k
  · subst l
    simp [axisReflection, signedPermutation, ε, sub_eq_add_neg]
  · simp [axisReflection, signedPermutation, ε, hl]

theorem square_mirror (h : Threshold.BoundaryState β ν) (hU : Continuous U) (k : Fin 3) (s : ℤ) :
    ∫ σ, ‖U (σ ∘ (Normal.axis k).mirror s)‖ ^ 2 ∂ν.toMeasure = square ν U :=
  Growth.integral_preserving (mirror_preserving h k s) (F := fun σ => ‖U σ‖ ^ 2)
    (hU.norm.pow 2)

/-- A reflected square is at most the mean square. -/
theorem echo_le_square (h : Threshold.BoundaryState β ν) (hU : Continuous U) (k : Fin 3) (s : ℤ) :
    echo ν U (.axis k) s ≤ square ν U := by
  have hm : Continuous fun σ : SpinConfiguration N => U (σ ∘ (Normal.axis k).mirror s) :=
    hU.comp (continuous_pi fun x => continuous_apply _)
  have hi {f : SpinConfiguration N → ℝ} (hf : Continuous f) : Integrable f ν.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 := square_mirror h hU k s
  calc _ ≤ ∫ σ, (‖U σ‖ ^ 2 + ‖U (σ ∘ (Normal.axis k).mirror s)‖ ^ 2) / 2 ∂ν.toMeasure := by
        refine integral_mono (hi (Complex.continuous_re.comp
          (hU.mul (Complex.continuous_conj.comp hm))))
          (hi (((hU.norm.pow 2).add (hm.norm.pow 2)).div_const 2)) fun σ => ?_
        have h2 := Complex.re_le_norm (U σ * conj (U (σ ∘ (Normal.axis k).mirror s)))
        rw [norm_mul, RCLike.norm_conj] at h2
        refine h2.trans ?_
        nlinarith [sq_nonneg (‖U σ‖ - ‖U (σ ∘ (Normal.axis k).mirror s)‖)]
    _ = square ν U := by
        rw [integral_div]
        have h3 := integral_add (μ := ν.toMeasure) (f := fun σ => ‖U σ‖ ^ 2)
          (g := fun σ => ‖U (σ ∘ (Normal.axis k).mirror s)‖ ^ 2) (hi (hU.norm.pow 2)) (hi (hm.norm.pow 2))
        rw [h3, h1, square]
        ring

theorem sixfold_le_square (h : Threshold.BoundaryState β ν) (hU : Continuous U) (D : ℕ) :
    sixfold ν U D ≤ 6 * D * square ν U := by
  rw [sixfold]
  calc _ ≤ (D : ℝ) * ∑ _k : Fin 3, (square ν U + square ν U) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          add_le_add (echo_le_square h hU k _) (echo_le_square h hU k _)) (Nat.cast_nonneg D)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- The rotation of all spins in the plane of two components. -/
def turn (h : i ≠ j) (s : ℝ) (σ : SpinConfiguration N) : SpinConfiguration N :=
  Critical.rotate (Critical.planeRotation h s) σ

theorem turn_apply (h : i ≠ j) (s : ℝ) (σ : SpinConfiguration N) (x : Site) (k : Fin N) :
    (turn h s σ x).val k = if k = i then Real.cos s * (σ x).val i + Real.sin s * (σ x).val j
      else if k = j then -Real.sin s * (σ x).val i + Real.cos s * (σ x).val j else (σ x).val k := by
  change Critical.planeTurn i j s (σ x).val k = _
  simp only [Critical.planeTurn, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  split_ifs <;> ring

theorem continuous_turn (h : i ≠ j) :
    Continuous fun p : SpinConfiguration N × ℝ => turn h p.2 p.1 := by
  have hc (x : Site) (k : Fin N) : Continuous fun p : SpinConfiguration N × ℝ => (p.1 x).val k :=
    (EuclideanSpace.proj k).continuous.comp
      (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst))
  have hv (x : Site) : Continuous fun p : SpinConfiguration N × ℝ => (turn h p.2 p.1 x).val := by
    have hk : Continuous fun p : SpinConfiguration N × ℝ => fun k => (turn h p.2 p.1 x).val k := by
      refine continuous_pi fun k => ?_
      simp only [turn_apply]
      split_ifs
      · exact ((Real.continuous_cos.comp continuous_snd).mul (hc x i)).add
          ((Real.continuous_sin.comp continuous_snd).mul (hc x j))
      · exact ((Real.continuous_sin.comp continuous_snd).neg.mul (hc x i)).add
          ((Real.continuous_cos.comp continuous_snd).mul (hc x j))
      · exact hc x k
    exact (PiLp.continuous_toLp 2 _).comp hk
  exact continuous_pi fun x => (hv x).subtype_mk _

theorem turn_add (h : i ≠ j) (s t : ℝ) (σ : SpinConfiguration N) :
    turn h s (turn h t σ) = turn h (s + t) σ := by
  funext x
  refine Subtype.ext (PiLp.ext fun k => ?_)
  have hij : ¬ j = i := fun e => h e.symm
  simp only [turn_apply, ite_true, ite_eq_right hij, Real.cos_add, Real.sin_add]
  split_ifs <;> ring

theorem turn_period (h : i ≠ j) (s : ℝ) (σ : SpinConfiguration N) :
    turn h (s + 2 * π) σ = turn h s σ := by
  funext x
  refine Subtype.ext (PiLp.ext fun k => ?_)
  simp only [turn_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem turn_preserving (hi : Threshold.BoundaryState β ν) (h : i ≠ j) (s : ℝ) :
    MeasurePreserving (turn (N := N) h s) ν.toMeasure ν.toMeasure :=
  (Growth.reflected hi).2.1 _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
