module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Information

/-! # Prediction of one new two-sign magnetic answer -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    {A : Finset Tag} {j : Tag}

/-- Conditional mean of the two clipped coordinates. -/
def prediction (A : Finset Tag) (p : Sample) (j : Tag) (i : Fin 2) :=
  ∫ σ, Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i ∂(state ν X U J D A p).toMeasure

theorem prediction_bound (A : Finset Tag) (p : Sample) (j : Tag) (i : Fin 2) :
    |prediction ν X U J D A p j i| ≤ 1 / 4 := by
  rw [prediction,← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one,one_mul] using
    norm_integral_le_of_norm_le_const
      (μ := (state ν X U J D A p).toMeasure)
      (f := fun σ => Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i)
      (ae_of_all _ fun σ => (Real.norm_eq_abs _).trans_le (Relay.abs_clipped _ _))

theorem predict (hj : j ∉ A) (p : Sample) :
    density ν X U J D (insert j A) p / density ν X U J D A p =
      Relay.law (prediction ν X U J D A p j) (p.2 j) := by
  refine Eq.trans ?_ (Relay.integral_trial (state ν X U J D A p) j.2.1 j.2.2 (p.2 j))
  rw [state_average ν X U J D A p (Relay.continuous_trial _ _ _).measurable]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  dsimp only [weight,factor]
  rw [prod_insert hj]
  change _ * (channel j _ * _) = _ * _ * channel j (fill (U \ J) (p,η))
  ac_rfl

theorem conditional_fresh (hj : j ∉ A) (p : Sample) :
    conditional ν X U (labels (White.labels J D) A) (fresh {j}) p =
      Relay.law (prediction ν X U J D A p j) (p.2 j) := by
  have hu : labels (White.labels J D) A ∪ fresh {j} =
      labels (White.labels J D) (insert j A) := by
    rw [labels,labels,union_assoc,← fresh_union,union_comm A,singleton_union]
  have h₁ : (White.labels J D).toLeft = J := by
    ext i
    simp [White.labels]
  have h₂ : (White.labels J D).toRight = D := by
    ext ⟨i,v⟩
    simp [White.labels,truth]
  simp only [conditional,hu,likelihood,labels_left,labels_right,h₁,h₂]
  exact predict ν X U J D hj p

theorem predict_replace (hj : j ∉ A) (p : Sample) (y : Relay.Bit) :
    density ν X U J D (insert j A) (replace j (p,y)) / density ν X U J D A p =
      Relay.law (prediction ν X U J D A p j) y := by
  refine Eq.trans ?_ (Relay.integral_trial (state ν X U J D A p) j.2.1 j.2.2 y)
  rw [state_average ν X U J D A p (Relay.continuous_trial _ _ _).measurable]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  let t := fill (U \ J) (p,η)
  change White.weight ν X U D t.1 * factor (insert j A) (replace j (t,y)) =
    White.weight ν X U D t.1 * factor A t * Relay.trial j.2.1 j.2.2 t.1.1 y
  rw [factor_insert hj]
  simp only [channel,replace,Function.update_self]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
