module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Translation of just the first magnetic window on the original lattice.
Its limiting variation is supplied by the convergence of the same magnetic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology
open OrderedPhase.Wick (axisDerivative)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

/-- The translational variation for the rigid motion on each test window. -/
def variation (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (n : ℕ) (u : Test) : ℝ :=
  let a := mesh n
  (-u.speed) * ∫ σ, ((z a).val * S a σ (componentTest 0 (axisDerivative 0 u.left))) *
    ((z a).val * S a σ (componentTest 0 u.right)) ∂ν.toMeasure

theorem variation_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (z : Spacing → Spacing) (n : ℕ) (u : Test) :
    variation ν S z n u = -u.speed * mixedMoment (law ν S z (mesh n))
      ![componentTest 0 (axisDerivative 0 u.left), componentTest 0 u.right] := by
  have he := (lattice_scaled hS z).mixedMoment_map ν (mesh n)
    ![componentTest 0 (axisDerivative 0 u.left), componentTest 0 u.right]
  simp only [law, variation, he, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem tendsto_variation (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (hi : IsStressInsertion G Δ B T)
    (hw : Ward μ Δ T) (u : Test) :
    Tendsto (fun n => variation ν S z n u) atTop
      (𝓝 (wardResponse μ Δ (velocity u.stream) u.magnetic)) := by
  have ht := (hl.2 2
    ![componentTest 0 (axisDerivative 0 u.left), componentTest 0 u.right]).2.2
  have hn := (ht.comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing mesh_vanishing)).const_mul
    (-u.speed)
  rw [← reading_sum hi hw u, reading_sum_integral hi hw u]
  simp_rw [variation_eq ν hS]
  simpa only [Function.comp_def, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] using! hn

/-- Passing the error in the microscopic Ward formula to zero uses only
the two real magnetic moments selected by this rigid velocity. -/
theorem trueWard_of_variation (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (hi : IsStressInsertion G Δ B T)
    (hw : Ward μ Δ T) {L : ℕ → Test → ℝ}
    (herr : ∀ u, Tendsto (fun n => L n u - variation ν S z n u) atTop (𝓝 0)) :
    TrueWard μ Δ L := by
  intro u
  have he := (herr u).add (tendsto_variation hS hl hi hw u)
  rw [zero_add] at he
  exact he.congr fun _ => sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
