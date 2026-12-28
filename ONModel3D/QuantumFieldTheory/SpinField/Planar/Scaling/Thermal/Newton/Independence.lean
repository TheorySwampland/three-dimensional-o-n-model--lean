module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Motion.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairKernel
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment
import Mathlib.Probability.Independence.Integration

/-! An internal reflection annihilates mixed component pairs before
taking either limit. For a Newton limit the full Gaussian law therefore
splits into independent longitudinal and transverse readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory ProbabilityTheory StatisticalMechanics.PhaseDiagram
open OrderedPhase.Flat (exists_continuous_tensor)

variable {D : ℝ} {P : FieldLaw 2}

theorem InWindow.orthogonal (h : InWindow D P) (f g : RealTest) :
    (∫ ω, ω (componentTest 0 f) * ω (componentTest 1 g) ∂P.toMeasure) = 0 := by
  obtain ⟨b, u, _, _, hl⟩ := h
  refine tendsto_nhds_unique (NonGaussian.Ratio.tendsto_pair hl _ _)
    (tendsto_const_nhds.congr fun k => ?_)
  let l : Fin 2 → Fin (2 : ℕ+) := ![0,1]
  let w : Fin 2 → RealTest := ![f,g]
  obtain ⟨T, _, ht⟩ := exists_continuous_tensor 2
  have hi := tensor_limit (b k) (u k) l w _ (ht _)
  have hz : l 0 ≠ l 1 := by decide
  simp only [jointSum_apply,jointWeight,spinMoment,Fin.prod_univ_two,
    (input (b k)).symmetric.coordinate_pair_zero hz,mul_zero,Complex.ofReal_zero,
    zero_mul,Finset.sum_const_zero] at hi
  have he := Complex.ofReal_eq_zero.mp (tendsto_nhds_unique hi tendsto_const_nhds)
  simpa only [mixedMoment,Fin.prod_univ_two,l,w,Matrix.cons_val_zero,
    Matrix.cons_val_one] using he.symm

theorem InWindow.gaussian_vector (h : InWindow D P) (hn : Newton P)
    {I : Type*} [Fintype I] (f : I → SpinTest 2) :
    HasGaussianLaw (fun ω : Field 2 => fun i => ω (f i)) P.toMeasure := by
  classical
  let X (ω : Field 2) (i : I) := ω (f i)
  have hx : Measurable X :=
    Measurable.of_eval fun i => (continuous_eval_const (f i)).measurable
  refine ⟨hx.aemeasurable, isGaussian_of_isGaussian_map fun L => ?_⟩
  let a (i : I) := L (Pi.single i 1)
  have he : L ∘ X = fun ω : Field 2 => ω (∑ i, a i • f i) := by
    funext ω
    rw [Function.comp_apply, ← Finset.univ_sum_single (X ω), map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Pi.single i (X ω i) = X ω i • (Pi.single i 1 : I → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  change IsGaussian ((P.toMeasure.map X).map L)
  rw [Measure.map_map L.continuous.measurable hx, he]
  exact h.gaussian hn _

theorem InWindow.independent (h : InWindow D P) (hn : Newton P) (d : RealTest)
    {I : Type*} [Fintype I] (w : I → RealTest) :
    IndepFun (fun ω : Field 2 => ω (componentTest 0 d))
      (fun ω : Field 2 => fun i => ω (componentTest 1 (w i))) P.toMeasure := by
  let X (_ : Unit) (ω : Field 2) := ω (componentTest 0 d)
  let Y (i : I) (ω : Field 2) := ω (componentTest 1 (w i))
  let f : Unit ⊕ I → SpinTest 2 :=
    Sum.elim (fun _ : Unit => componentTest 0 d) (fun i => componentTest 1 (w i))
  have hxy : IsGaussianProcess (Sum.elim X Y) P.toMeasure := by
    have he : Sum.elim X Y = fun s ω => ω (f s) := by
      funext s
      cases s <;> rfl
    rw [he]
    exact ⟨fun S => h.gaussian_vector hn (fun s : ↥S => f s.val)⟩
  have hc (j : Unit) (i : I) : covariance (X j) (Y i) P.toMeasure = 0 := by
    simp only [covariance, X, Y, h.centered, sub_zero, h.orthogonal]
  have hi := hxy.indepFun_of_covariance_eq_zero
    (fun _ => (continuous_eval_const _).measurable.aemeasurable)
    (fun i => (continuous_eval_const _).measurable.aemeasurable) hc
  exact hi.comp (measurable_pi_apply ()) measurable_id

namespace Newton

def weight (f g : RealTest) (t : ℝ) (ω : Field 2) : ℝ :=
  Real.exp (t * ω (componentTest 0 (f + g)))

def tilted (f g : RealTest) (t : ℝ) (ω : Field 2) : ℝ :=
  weight f g t ω * (ω (componentTest 1 f) * ω (componentTest 1 g))

theorem weight_continuous (f g : RealTest) (t : ℝ) : Continuous (weight f g t) :=
  ((continuous_eval_const _).const_mul t).rexp

theorem tilted_continuous (f g : RealTest) (t : ℝ) : Continuous (tilted f g t) :=
  (weight_continuous f g t).mul ((continuous_eval_const _).mul (continuous_eval_const _))

theorem split (h : InWindow D P) (hn : Newton P) (f g : RealTest) (t : ℝ) :
    (∫ ω, tilted f g t ω ∂P.toMeasure) =
      (∫ ω, weight f g t ω ∂P.toMeasure) *
      (∫ ω, ω (componentTest 1 f) * ω (componentTest 1 g) ∂P.toMeasure) := by
  have hi : IndepFun (weight f g t)
      (fun ω : Field 2 => ω (componentTest 1 f) * ω (componentTest 1 g)) P.toMeasure :=
    (h.independent hn (f + g) ![f,g]).comp
      (show Measurable (fun x : ℝ => Real.exp (t * x)) by fun_prop)
      (show Measurable (fun y : Fin 2 → ℝ => y 0 * y 1) by fun_prop)
  exact hi.integral_mul_eq_mul_integral (weight_continuous f g t).aestronglyMeasurable
    ((continuous_eval_const _).mul (continuous_eval_const _)).aestronglyMeasurable

end Newton
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
end
