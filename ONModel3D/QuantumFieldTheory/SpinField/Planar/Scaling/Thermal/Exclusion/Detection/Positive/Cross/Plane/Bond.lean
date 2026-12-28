module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample

/-! A step through the actual lattice is the reflection form at the
bond adjacent to the observed plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open CenterPlane (observed observed_le dependsOn_of_observed)
open NonGaussian.Threshold (free_at_chi)
open Transfer (plane)
open Wall (Observable vacuum)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

theorem current (x : State) : Measurable (value x) :=
  (measured x).mono (observed_le 2 _) le_rfl

theorem reflected (x : State) (σ : SpinConfiguration 2) :
    value x (Stiffness.Markov.reindex (Transfer.move 1).symm σ) =
      value x (σ ∘ axisReflection 2 (-1)) := by
  refine dependsOn_of_observed (measured x) fun z hz => congrArg σ ?_
  have he : z 2 = 0 := hz
  change -(Pi.single 2 ((1 : ℕ) : ℤ) : Site) + z = _
  ext i
  by_cases hi : i = 2
  · subst i
    simp [axisReflection,he]
  · simp [axisReflection,hi]

theorem form (x y : State) :
    ⟪heat x,y⟫_ℝ = ∫ σ, value x (σ ∘ axisReflection 2 (-1)) * value y σ ∂vacuum := by
  let f := value x ∘ Stiffness.Markov.reindex (Transfer.move 1).symm
  have hf : MemLp f 2 vacuum := (square x).comp_measurePreserving (backward 1)
  have ht := Stiffness.Markov.integral_mul_condExp (hf.integrable one_le_two)
    (measured y).stronglyMeasurable (hf.integrable_mul (square y))
  rw [Disk.pairing]
  refine (integral_congr_ae ((projected x).mul (EventuallyEq.rfl (f := value y)))).trans
    (ht.symm.trans ?_)
  exact integral_congr_ae (.of_forall fun σ => congrArg (· * value y σ) (reflected x σ))

theorem symmetric : heat.IsSymmetric := by
  intro x y
  change ⟪heat x,y⟫_ℝ = ⟪x,heat y⟫_ℝ
  rw [real_inner_comm (heat y) x,form,form]
  have hm : Measurable (fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (-1)) :=
    Measurable.of_eval fun z => measurable_pi_apply (axisReflection 2 (-1) z)
  have hf : Measurable (fun σ : SpinConfiguration 2 =>
      value x (σ ∘ axisReflection 2 (-1)) * value y σ) :=
    ((current x).comp hm).mul (current y)
  rw [← Stress.Fixed.Shell.integral_flip free_at_chi 2 (-1) hf]
  have he (σ : SpinConfiguration 2) :
      (σ ∘ axisReflection 2 (-1)) ∘ axisReflection 2 (-1) = σ := by
    funext z
    simp [axisReflection]
  simp only [he,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane
end
