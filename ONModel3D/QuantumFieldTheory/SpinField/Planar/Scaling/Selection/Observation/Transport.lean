module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Deviation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Scale

/-! Differentiation on a fixed law with the tests moving. Restoring
the normalization removed by the orbit leaves only the spatial part
of the generator, even for overlapping tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical NonGaussian MeasureTheory
open FirstZero.Ball (RealWord)
open Speed (spacing)
open Equator.Orbit
open Equator.Law (word_act)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {n : ℕ}

theorem variation_act (p : RealTest) (r : Spacing) (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (μ : FieldLaw 2) :
    variation (act p r μ) l f = (deviation p (pullLaw r μ))⁻¹ ^ n *
      variation μ l (Dilation.probe r ∘ f) := by
  rw [variation, variation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [word_act]
  have he : Dilation.probe r ∘ Function.update f j (generator (f j)) =
      Function.update (Dilation.probe r ∘ f) j (generator ((Dilation.probe r ∘ f) j)) := by
    funext k
    by_cases h : k = j
    · subst k
      simp only [Function.comp_apply, Function.update_self, generator_probe]
    · simp only [Function.comp_apply, Function.update_of_ne h]
  rw [he]

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)

include hν hS hp hμ

/-- Exact derivative when the spacetime arguments alone are scaled. -/
theorem hasDerivAt_pull_word (l : Fin n → Fin 2) (f : Fin n → RealTest) (d : ℝ) :
    let g := Dilation.probe (spacing d) ∘ f
    HasDerivAt (fun t => RealWord μ l (Dilation.probe (spacing t) ∘ f))
      (variation μ l g + n * 3 * RealWord μ l g) d := by
  let D (t : ℝ) := deviation p (pullLaw (spacing t) μ)
  have hn (t : ℝ) : D t ≠ 0 :=
    (deviation_pull_pos hp (cluster_unit hν hS hp hμ).1 (spacing t)).ne'
  have hm (t : ℝ) : D t ^ n * RealWord (timeAct p t μ) l f =
      RealWord μ l (Dilation.probe (spacing t) ∘ f) := by
    rw [timeAct, word_act, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hn t), one_pow, one_mul]
  have hv : D d ^ n * variation (timeAct p d μ) l f =
      variation μ l (Dilation.probe (spacing d) ∘ f) := by
    rw [timeAct, variation_act, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hn d), one_pow, one_mul]
  dsimp only
  have hd := (hasDerivAt_deviation_pow hν hS hp hμ n d).fun_mul
    (hasDerivAt_orbit_word hν hS hp hμ l f d)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hm t).symm)).congr_deriv ?_
  rw [← hv, ← hm d]
  unfold D
  ring

/-- The infinitesimal identity on all dilates of a single test family
integrates to the exact homogeneous power for that family. -/
theorem homogeneous_word (Δ : ℝ) (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (h : ∀ r : Spacing, variation μ l (Dilation.probe r ∘ f) =
      -(n : ℝ) * Δ * RealWord μ l (Dilation.probe r ∘ f)) (r : Spacing) :
    RealWord μ l (Dilation.probe r ∘ f) = (r.val ^ (Δ - 3)) ^ n * RealWord μ l f := by
  let M (t : ℝ) := RealWord μ l (Dilation.probe (spacing t) ∘ f)
  let c := (Δ - 3) * n
  let F (t : ℝ) := Real.exp (t * c) * M t
  have hd (t : ℝ) : HasDerivAt M (-c * M t) t := by
    refine (hasDerivAt_pull_word hν hS hp hμ l f t).congr_deriv ?_
    rw [h]
    unfold M c
    ring
  have hz (t : ℝ) : HasDerivAt F 0 t := by
    refine ((((hasDerivAt_id' t).mul_const c).exp).fun_mul (hd t)).congr_deriv ?_
    ring
  have he := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) 0 (-Real.log r.val)
  have h0 : Dilation.probe (spacing 0) ∘ f = f := by
    funext i
    apply SchwartzMap.ext
    intro x
    change f i (Real.exp (-(0 : ℝ)) • x) = _
    rw [neg_zero, Real.exp_zero, one_smul]
  simp only [F, M, h0, zero_mul, Real.exp_zero, one_mul, Speed.spacing_neg_log] at he
  rw [Real.rpow_def_of_pos r.property, ← Real.exp_mul_natCast, mul_assoc, he, ← mul_assoc,
    ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
