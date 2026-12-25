module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Distribution
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TensorContinuity
import NonzeroQFT.OSTensorPower

/-! Joint continuity of all mixed moments represented by one moment family,
as needed for the one-step flat limits of large-charge/exponent.md. A vector
test is the sum of its components, and each component word is a continuous
functional of the product test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest MomentFamily RepresentsMoments componentTest projectTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor clusterTensor_apply exists_realTensor)

variable {N : ℕ+} {μ : FieldLaw N} {M : MomentFamily N} {n : ℕ}

/-- The product test depends continuously on its factors. -/
theorem exists_continuous_tensor (n : ℕ) :
    ∃ T : (Fin n → RealTest) → Test 2 n, Continuous T ∧
      ∀ f x, T f x = (∏ i, f i (x i) : ℝ) := by
  induction n with
  | zero =>
    obtain ⟨t,ht⟩ := exists_realTensor 0 Fin.elim0
    exact ⟨fun _ => t,continuous_const,fun f x => by simp [ht]⟩
  | succ n ih =>
    obtain ⟨T,hT,ht⟩ := ih
    let L : RealTest →L[ℝ] Test 2 1 := (SchwartzMap.postcompCLM Complex.ofRealCLM).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ (Point 2)))
    refine ⟨fun f => clusterTensor (T (fun i => f i.castSucc)) (L (f (Fin.last n))) 0,?_,?_⟩
    · exact (Critical.Rotation.continuous_pair_tensor 0).comp
        ((hT.comp (continuous_pi fun i => continuous_apply i.castSucc)).prodMk
          (L.continuous.comp (continuous_apply (Fin.last n))))
    · intro f x
      rw [clusterTensor_apply,ht,Fin.prod_univ_castSucc,Complex.ofReal_mul]
      simp only [sub_zero]
      rfl

theorem continuous_component_moment (hm : RepresentsMoments μ M) (l : Fin n → Fin N) :
    Continuous (fun f : Fin n → RealTest =>
      mixedMoment μ (fun i => componentTest (l i) (f i))) := by
  obtain ⟨T,hT,ht⟩ := exists_continuous_tensor n
  refine (Complex.continuous_re.comp ((M n l).continuous.comp hT)).congr fun f => ?_
  simp only [Function.comp_apply,hm.tensor l f (T f) (ht f),Complex.ofReal_re]

/-- Expand every slot in the standard basis of the spin space. -/
theorem mixedMoment_component
    (hi : ∀ (l : Fin n → Fin N) (f : Fin n → RealTest),
      Integrable (fun ω : Field N => ∏ i, ω (componentTest (l i) (f i))) μ.toMeasure)
    (f : Fin n → SpinTest N) :
    mixedMoment μ f = ∑ l : Fin n → Fin N,
      mixedMoment μ (fun i => componentTest (l i) (projectTest (l i) (f i))) := by
  have he (ω : Field N) : ∏ i, ω (f i) = ∑ l : Fin n → Fin N,
      ∏ i, ω (componentTest (l i) (projectTest (l i) (f i))) := by
    rw [← Fintype.prod_sum (fun i j => ω (componentTest j (projectTest j (f i))))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_sum,Critical.sum_component_project]
  simp only [mixedMoment,he]
  exact integral_finsetSum _ fun l _ => hi l fun i => projectTest (l i) (f i)

theorem continuous_moment (hm : RepresentsMoments μ M) (n : ℕ) :
    Continuous (fun f : Fin n → SpinTest N => mixedMoment μ f) := by
  refine (continuous_finsetSum Finset.univ fun l _ => (continuous_component_moment hm l).comp
    (continuous_pi fun i => (projectTest (l i)).continuous.comp (continuous_apply i))).congr
    fun f => ?_
  exact (mixedMoment_component (fun l f => (hm n l f).1) f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
