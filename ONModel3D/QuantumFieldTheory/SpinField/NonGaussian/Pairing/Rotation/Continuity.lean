module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Distribution
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TensorContinuity
import NonzeroQFT.OSTensorPower

/-! Continuity on product tests for the extension from nonnegative windows
in os/gaussian.md. The moment distributions include all coincidence terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor clusterTensor_apply exists_realTensor)

/-- Append the last window with zero relative translation. -/
private theorem continuous_tensor (n : ℕ) :
    ∃ T : (Fin n → RealTest) → Test 2 n, Continuous T ∧
      ∀ f x, T f x = (∏ i, f i (x i) : ℝ) := by
  induction n with
  | zero =>
    obtain ⟨t,ht⟩ := exists_realTensor 0 Fin.elim0
    refine ⟨fun _ => t,continuous_const,fun f x => ?_⟩
    simp [ht]
  | succ n ih =>
    obtain ⟨T,hT,ht⟩ := ih
    let e : Config 2 1 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.funUnique (Fin 1) ℝ (Point 2)
    let L : RealTest →L[ℝ] Test 2 1 :=
      (SchwartzMap.postcompCLM Complex.ofRealCLM).comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e)
    refine ⟨fun f => clusterTensor (T (fun i => f i.castSucc)) (L (f (Fin.last n))) 0,
      (Critical.Rotation.continuous_pair_tensor 0).comp
        ((hT.comp (continuous_pi fun i => continuous_apply i.castSucc)).prodMk
          (L.continuous.comp (continuous_apply (Fin.last n)))),fun f x => ?_⟩
    rw [clusterTensor_apply,ht,Fin.prod_univ_castSucc,Complex.ofReal_mul]
    simp only [sub_zero]
    rfl

/-- The represented field law needs no additional regularity assumption.
Each fixed component word gives a jointly continuous real moment. -/
theorem continuous_component_moment {μ : FieldLaw 2} {M : MomentFamily 2}
    (hm : RepresentsMoments μ M) {n : ℕ} (l : Fin n → Fin 2) :
    Continuous (fun f : Fin n → RealTest =>
      mixedMoment μ (fun i => componentTest (l i) (f i))) := by
  obtain ⟨T,hT,ht⟩ := continuous_tensor n
  refine (Complex.continuous_re.comp ((M n l).continuous.comp hT)).congr fun f => ?_
  simp only [Function.comp_apply,hm.tensor l f (T f) (ht f),Complex.ofReal_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
