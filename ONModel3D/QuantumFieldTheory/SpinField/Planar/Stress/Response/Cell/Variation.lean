module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Removal

/-! The cell average commutes with the derivative used in the rigid
translation. The two magnetic windows remain separated, so replacing both
values in the variation requires only the ordinary two-spin word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}
    {p : Part} {Y : ℕ → Observable} {u : Test}

namespace Buffer

variable (d : Buffer u)

theorem variation_grid (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (z : Spacing → Spacing) (n : ℕ) (r : ℝ) :
    variation ν S z n (d.sample r) = -u.speed * gridSum (mesh n) (d.derivativePair r)
      (spinKernel ν z (mesh n) (fun _ => 0)) := by
  let f : Fin 2 → RealTest := ![axisDerivative 0 (d.sample r).left, (d.sample r).right]
  have hf (i : Fin 2) : HasCompactSupport ⇑(f i) := by
    fin_cases i
    · exact compact_axisDerivative 0 (d.sample r).compact_left
    · exact (d.sample r).compact_right
  have he : ![componentTest (N := 2) 0 (axisDerivative 0 (d.sample r).left),
      componentTest 0 (d.sample r).right] = fun i => componentTest 0 (f i) := by
    funext i
    fin_cases i <;> rfl
  rw [variation_eq ν hS, he]
  erw [magnetic_moment ν hS z (mesh n) (fun _ => 0) hf]
  simp only [spinGrid, one_mul, magneticWeight, Fin.prod_univ_two,
    f, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem tendsto_variation_delta (hS : IsRawField S)
    (ht : IsConformalStressTensor μ K Δ B G T)
    (hsep : Separated ν Δ B z D (correlations G) mesh) :
    Tendsto (fun n => variation ν S z n (d.family n) - variation ν S z n u)
      atTop (𝓝 0) := by
  let l : Fin 2 → Fin 2 := fun _ => 0
  have hb := bounded_meshDifferences (K := correlations G)
    (fun _ _ => ht.conformal.smooth _ _) hsep (s := Slot.spin ∘ l)
    (fun _ => trivial) [] d.pair_compact d.pair_injective
  simp only [differences, List.foldr_nil, word_spin] at hb
  have hd := (tendsto_grid_delta (F := d.derivativePair)
    (X := fun n => spinKernel ν z (mesh n) l) mesh_vanishing d.pair_compact
    d.continuous_derivativePair d.derivativePair_support hb).const_mul (-u.speed)
  rw [mul_zero] at hd
  refine hd.congr fun n => ?_
  dsimp only [family]
  rw [mul_sub, ← d.variation_grid ν hS z n _, ← d.variation_grid ν hS z n _, d.sample_zero]

theorem tendsto_variation (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (ht : IsConformalStressTensor μ K Δ B G T)
    (hsep : Separated ν Δ B z D (correlations G) mesh) :
    Tendsto (fun n => variation ν S z n (d.family n)) atTop
      (𝓝 (wardResponse μ Δ (velocity u.stream) u.magnetic)) := by
  have he := (d.tendsto_variation_delta hS ht hsep).add
    (Response.tendsto_variation hS hl ht.insertion ht.ward u)
  simpa only [zero_add, sub_add_cancel] using he

end Buffer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell
end
