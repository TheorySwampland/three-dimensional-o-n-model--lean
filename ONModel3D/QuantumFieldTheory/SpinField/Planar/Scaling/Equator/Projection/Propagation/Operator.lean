module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.RealTime

/-! The real-time Ward residual has a continuous complex-linear
boundary functional, even on noncompact Schwartz tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation

open QFTInfra.Foundation UniqueCFT.Tube
open Critical.Rotation (productTest productTest_apply)
open Critical (RealTest)

variable {n : ℕ}

def coordinate (i : Fin n) (j : Fin 3) : Test 2 n →L[ℂ] Test 2 n :=
  SchwartzMap.smulLeftCLM ℂ (fun x : Config 2 n => (x i j : ℂ))

def multiplier (i : Fin n) (j : Fin 3) : Test 2 n →L[ℂ] Test 2 n :=
  if j = 0 then (1/2 : ℂ) • ((coordinate i 0).comp (coordinate i 0) +
    (coordinate i 1).comp (coordinate i 1) + (coordinate i 2).comp (coordinate i 2))
  else (coordinate i j).comp (coordinate i 0)

private theorem multiplier_apply (i : Fin n) (j : Fin 3) (f : Test 2 n) :
    multiplier i j f = velocityTest i j f := by
  unfold velocityTest multiplier
  split <;> rfl

def componentCLM (Δ : ℝ) (i : Fin n) : Test 2 n →L[ℂ] Test 2 n :=
  (Δ : ℂ) • coordinate i 0 - ∑ j : Fin 3, (SchwartzMap.evalCLM ℂ _ _ (basis i j)).comp
    ((SchwartzMap.fderivCLM ℂ _ _).comp (multiplier i j))

private theorem component_apply (Δ : ℝ) (i : Fin n) (f : Test 2 n) :
    componentCLM Δ i f = transpose Δ i f := by
  simp only [componentCLM, sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    multiplier_apply, transpose]
  rfl

def operator (Δ : ℝ) (w : Test 2 n →L[ℂ] ℂ) : Test 2 n →L[ℂ] ℂ :=
  ∑ i, w.comp (componentCLM Δ i)

theorem operator_apply (Δ : ℝ) (w : Test 2 n →L[ℂ] ℂ) (f : Test 2 n) :
    operator Δ w f = ∑ i, w (transpose Δ i f) := by
  simp only [operator, sum_apply, ContinuousLinearMap.comp_apply, component_apply]

private theorem tensor (f : Fin n → RealTest) (x : Config 2 n) :
    productTest f x = ∏ i, (f i (x i) : ℂ) := by
  rw [productTest_apply, Complex.ofReal_prod]

theorem operator_product {Δ : ℝ} (w : Test 2 n →L[ℂ] ℂ) (f g : Fin n → RealTest)
    (hg : ∀ i x, g i x = UniqueCFT.Diamond.realTimeVariation Δ (f i) x) :
    operator Δ w (productTest f) = ∑ i, w (productTest (Function.update f i (g i))) := by
  rw [operator_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg w (SchwartzMap.ext fun x => ?_)
  exact (transpose_product Δ (tensor f) i (hg i) x).trans (tensor _ x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation
end
