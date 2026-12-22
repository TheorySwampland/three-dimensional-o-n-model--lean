module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Labels

/-! Only balanced charge sectors survive the common rotation. Their positive and negative label sums agree exactly with the magnetic powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection

open MeasureTheory Sector Prediction
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean prior Admits projection)
open scoped InnerProductSpace ComplexConjugate
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r w : I → ℝ} {a : I}

def chosen (w q : I → ℝ) (k l : ℕ) (p : I → ℕ) :=
  labelSum w k fun r => labelSum w l (residual g q (r+p))

theorem vanish (w : I → ℝ) (k : ℕ) (F : (I → ℕ) → ℝ) (h : ∀ p, ∑ i, p i = k → F p = 0) :
    labelSum w k F = 0 := by
  induction k generalizing F with
  | zero => exact h 0 (by simp)
  | succ k ih =>
    rw [labelSum_succ]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (ih _ fun p hp => h _ ?_)
    rw [show p + Pi.single i 1 = p + Occupation.unit i from rfl]
    simp only [Pi.add_apply,Finset.sum_add_distrib,hp,Occupation.sum_unit]

theorem off (w q : I → ℝ) {k l : ℕ} {p : I → ℕ} (h : k + ∑ i, p i ≠ l) :
    chosen g w q k l p = 0 := by
  refine vanish _ _ _ fun r hr => vanish _ _ _ fun t ht => ?_
  have hd : ∑ i, (r+p) i ≠ ∑ i, t i := by
    simpa only [Pi.add_apply,Finset.sum_add_distrib,hr,ht] using h
  have hz := Occupation.unbalanced g hd q
  change tagged g q (r+p) t = 0 at hz
  rw [Sector.residual,hz,zero_div]

def atom (q : I → ℝ) (p n : I → ℕ) (σ : I → Spin 2) :=
  (Clone.term q p n (XY.points I σ)).re

def component (w q : I → ℝ) (k l : ℕ) (p : I → ℕ) (σ : I → Spin 2) :=
  let z := XY.points I σ
  (planar w q z ^ k * (conj (planar w q z)^l * Clone.term q p 0 z)).re

omit [DecidableEq I] in
theorem continuous_atom (q : I → ℝ) (p n : I → ℕ) : Continuous (atom q p n) :=
  Complex.continuous_re.comp ((Clone.term q p n).continuous.comp (XY.points I).continuous)

theorem component_eq (w q : I → ℝ) (k l : ℕ) (p : I → ℕ) (σ : I → Spin 2) :
    component w q k l p σ =
      labelSum w k fun r => labelSum w l (fun n => atom q (r+p) n σ) := by
  have he (u : I → ℕ) : labelSum w l (fun n => atom q u n σ) =
      (conj (planar w q (XY.points I σ))^l * Clone.term q u 0 (XY.points I σ)).re := by
    simpa only [atom,add_zero] using back q w (XY.points I σ) l u 0
  simp_rw [he,front]
  rfl

theorem continuous_component (w q : I → ℝ) (k l : ℕ) (p : I → ℕ) :
    Continuous (component w q k l p) := by
  rw [funext (component_eq w q k l p)]
  exact continuous_labelSum w k (F := fun r σ => labelSum w l (fun n => atom q (r+p) n σ))
    fun r => continuous_labelSum w l (F := atom q (r+p)) (fun _ => continuous_atom ..)

theorem component_mean (w q : I → ℝ) (k l : ℕ) (p : I → ℕ) :
    mean (LY.energy g q) (component w q k l p) = chosen g w q k l p := by
  have h := (LY.admits g q).1
  rw [funext (component_eq w q k l p),← linear_label _ h w k
    (F := fun r σ => labelSum w l (fun n => atom q (r+p) n σ))
    (fun r => continuous_labelSum w l (F := atom q (r+p)) (fun _ => continuous_atom ..))]
  refine congrArg (labelSum w k) (funext fun r => ?_)
  rw [← linear_label _ h w l (F := atom q (r+p)) (fun _ => continuous_atom ..)]
  exact congrArg (labelSum w l) (funext fun n => LY.moment_eq g q _ n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection
end
