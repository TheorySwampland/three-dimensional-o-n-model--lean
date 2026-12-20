module

public import ONModel3D.StatisticalMechanics.Prism.Edge
import Mathlib.MeasureTheory.Integral.Prod

/-! Symmetry and nonnegativity for the central edge of the free prism,
prism/bridge.md, lines 3–12 and 19–36. The state on each side of the
edge is absorbed into its corresponding test. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer

open MeasureTheory

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

theorem edge_swap (i j : ℕ) (F : C(X × X, ℝ)) :
    (∫ z, F z ∂(A.edge i j).toMeasure) = ∫ z, F (z.2, z.1) ∂(A.edge j i).toMeasure := by
  rw [integral_edge, integral_edge, show i + 1 + j = j + 1 + i by omega,
    ← integral_prod_swap (fun z => F z * A.density i j z)]
  simp only [Prod.swap, A.density_swap i j]

theorem edge_symm (m : ℕ) (F G : C(X, ℝ)) :
    (∫ z, F z.1 * G z.2 ∂(A.edge m m).toMeasure) =
      ∫ z, G z.1 * F z.2 ∂(A.edge m m).toMeasure := by
  let R : C(X × X, ℝ) := ⟨fun z => F z.1 * G z.2,
    (F.continuous.comp continuous_fst).mul (G.continuous.comp continuous_snd)⟩
  refine (A.edge_swap m m R).trans ?_
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm (F z.2) (G z.1))

theorem edge_psd (m : ℕ) (F : C(X, ℝ)) :
    0 ≤ ∫ z, F z.1 * F z.2 ∂(A.edge m m).toMeasure := by
  let R : C(X × X, ℝ) := ⟨fun z => F z.1 * F z.2,
    (F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd)⟩
  change 0 ≤ ∫ z, R z ∂(A.edge m m).toMeasure
  rw [integral_edge_pair]
  refine div_nonneg ((A.psd (A.state m * F)).trans_eq ?_) (A.partition_pos _).le
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [R, ContinuousMap.coe_mk, ContinuousMap.mul_apply, density_apply]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer
end
