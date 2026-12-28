module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Series
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Moment.Sign
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Walk

/-! The integrated coefficients remain nonnegative at every fixed
bond record. With no bonds observed they are exactly the two-colour
weights, of total mass equal to the XY partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour

open NonGaussian.Bridge (Graph vacuum)
open NonGaussian.Bridge.Chain (Z)
open Critical.AxialComparison MeasureTheory
open StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {I E : Type} [Fintype E] (g : Graph I E) (q : I → ℝ) (m : Mask E)

def coins (n : Config E) (η : I → Spin 2) : ℝ :=
  ∏ c, ∏ e, gate (m c e) (n c e) (argument g q η c e)

theorem slice_eq (n : Config E) (η : I → Spin 2) :
    slice g q m n η = term g q n η * coins g q m n η := by
  simp only [slice,piece,Finset.prod_mul_distrib,term,coins]

theorem result_blank (η : I → Spin 2) :
    result g q (blank E) η = planarWeight g.left g.right (g.weaken q) (planarCoords η) := by
  simp only [result,blank,value,argument,Fin.prod_univ_two,planarWeight,planarCoords,
    mul_add,Finset.sum_add_distrib,Real.exp_add,Real.exp_sum]
  rfl

variable [Fintype I]

theorem integral_planarWeight :
    (∫ η, planarWeight g.left g.right (g.weaken q) (planarCoords η) ∂spinProduct 2 I) =
      vacuum g q := by
  simp only [planarWeight_inner]
  exact NonGaussian.Bridge.Prediction.integral_density g q

def joint (n : Config E) : ℝ≥0∞ := ENNReal.ofReal (∫ η, slice g q m n η ∂spinProduct 2 I)

theorem slice_nonneg (n : Config E) :
    0 ≤ ∫ η, slice g q m n η ∂spinProduct 2 I := by
  classical
  let F := fun η => coins g q m n η * base g n
  have hF (η) : 0 ≤ F η := mul_nonneg (Finset.prod_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => (gate_mem _ _ _).1) (base_nonneg g n)
  have he (η ξ : I → Spin 2) (h : ∀ i : I, ∀ c : Fin 2, |(η i).val c| = |(ξ i).val c|) :
      F η = F ξ := by
    refine congrArg (· * base g n) (Finset.prod_congr rfl fun c _ =>
      Finset.prod_congr rfl fun e _ => gate_abs _ _ ?_)
    simp only [argument,abs_mul,h]
  have hh := Moment.nonneg (d g (n 0)) (d g (n 1)) q F hF he
  have hs (η) : slice g q m n η = F η * ∏ x,
      localPower (q x) (d g (n 0) x) (d g (n 1) x) (η x) := by
    rw [slice_eq,term_eq,mul_comm _ (coins g q m n η),← mul_assoc]
  simp only [hs]
  exact hh

theorem joint_sum :
    (∑' n, joint g q m n) = ENNReal.ofReal (∫ η, result g q m η ∂spinProduct 2 I) := by
  have h := integral_sum g q m
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (slice_nonneg g q m) h.summable]
  rfl

variable [DecidableEq I] {q}

theorem joint_blank (hq : 0 ≤ q) (n : Config E) :
    joint g q (blank E) n = weight g q n := by
  have he (η) : slice g q (blank E) n η = term g q n η := by
    simp [slice_eq,coins,blank,gate]
  simp only [joint,he,term_eq,integral_const_mul]
  have hh := integral_fintype_prod_eq_prod (E := fun _ : I => Spin 2)
    (fun x => localPower (q x) (d g (n 0) x) (d g (n 1) x)) (μ := fun _ => sphereLaw 2)
  refine congrArg ENNReal.ofReal (congrArg (base g n * ·) (hh.trans ?_))
  exact Finset.prod_congr rfl fun x _ => Moment.integral (hq x) _ _

theorem total (hq : 0 ≤ q) : (∑' n, weight g q n) = Z g q := by
  simp only [← joint_blank g hq, joint_sum, result_blank, integral_planarWeight, Z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour
end
