module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! The ordinary Euclidean Dirichlet form in the three physical coordinates.
The coordinate space carries the supremum norm, so the trace is taken over
the three coordinate derivatives explicitly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest)
open scoped Topology LineDeriv

def gradientEnergy (f : RealTest) : ℝ :=
  ∑ i : Fin 3, ∫ y, (fderiv ℝ f y (Pi.single i 1))^2

theorem gradientEnergy_nonneg (f : RealTest) : 0 ≤ gradientEnergy f :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

def negativeLaplace (f : RealTest) : RealTest :=
  -∑ i : Fin 3, ∂_{(Pi.single i 1 : Point 2)} (∂_{(Pi.single i 1 : Point 2)} f)

theorem negativeLaplace_apply (f : RealTest) (y : Point 2) :
    negativeLaplace f y =
      -∑ i : Fin 3, fderiv ℝ (fun x => fderiv ℝ f x (Pi.single i 1)) y (Pi.single i 1) := by
  simp only [negativeLaplace, neg_apply, sum_apply]
  rfl

theorem hasCompactSupport_negativeLaplace {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(negativeLaplace f)) := by
  have he : ⇑(negativeLaplace f) =
      -∑ i : Fin 3, fun y => fderiv ℝ (fun x => fderiv ℝ f x (Pi.single i 1)) y
        (Pi.single i 1) := by
    funext y
    rw [negativeLaplace_apply, Pi.neg_apply, Finset.sum_apply]
  rw [he]
  apply HasCompactSupport.neg
  apply HasCompactSupport.finset_sum
  intro i _
  exact (hf.fderiv_apply ℝ (Pi.single i 1)).fderiv_apply ℝ (Pi.single i 1)

theorem integral_mul_negativeLaplace (f : RealTest) :
    (∫ y, f y * negativeLaplace f y) = gradientEnergy f := by
  let v (i : Fin 3) : Point 2 := Pi.single i 1
  let g (i : Fin 3) : RealTest := ∂_{v i} f
  let q (i : Fin 3) : RealTest := ∂_{v i} (g i)
  have hi (i : Fin 3) : Integrable (fun y => f y * q i y) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f (q i)).integrable
  change (∫ y, f y * (-∑ i, q i : RealTest) y) = _
  simp only [neg_apply, sum_apply, mul_neg, Finset.mul_sum]
  rw [integral_neg, integral_finsetSum _ (fun i _ => hi i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) f (g i) (v i)
  simpa only [neg_neg, sq, q, g, v, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
    congrArg Neg.neg h

theorem gradientEnergy_pos {f : RealTest} (hne : f ≠ 0) : 0 < gradientEnergy f := by
  have hex : ∃ (i : Fin 3) (x : Point 2), fderiv ℝ f x (Pi.single i 1) ≠ 0 := by
    by_contra! h
    have hd (x : Point 2) : fderiv ℝ f x = 0 := by
      apply ContinuousLinearMap.coe_injective
      apply (Pi.basisFun ℝ (Fin 3)).ext
      intro i
      rw [Pi.basisFun_apply]
      exact h i x
    apply hne
    ext x
    have hc : (fun _ : Point 2 => f x) = ⇑f :=
      funext fun y => is_const_of_fderiv_eq_zero f.differentiable hd x y
    have ht := f.tendsto_cocompact
    rw [← hc] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  obtain ⟨i,x,hx⟩ := hex
  apply Finset.sum_pos' (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  refine ⟨i,Finset.mem_univ i,?_⟩
  let g : RealTest := ∂_{(Pi.single i 1 : Point 2)} f
  have hi : Integrable (fun y => g y ^ 2) := by
    simp only [sq]
    exact (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) g g).integrable
  exact integral_pos_of_integrable_nonneg_ne_zero (x := x) (g.continuous.pow 2) hi
    (fun _ => sq_nonneg _) (pow_ne_zero _ hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
