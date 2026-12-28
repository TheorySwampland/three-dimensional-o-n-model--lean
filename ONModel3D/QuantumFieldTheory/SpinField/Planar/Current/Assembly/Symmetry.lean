module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Unique
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Site

/-!
# Internal symmetry of the lattice limit

An orthogonal transformation of all spins preserves the free state. A
spin rotates with it and the bond current takes its determinant, since
the current is the determinant of the two spins at the ends of the bond.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (rotateConfig rotateSpin rotateLaw rotate_free)
open StatisticalMechanics.Cylinder.Vacuum (orthogonal)
open Lattice.Bound (IsLimit tendsto_cell)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
  {a : ℕ → Spacing} {H : Mixed} {n : ℕ} {U : Matrix (Fin 2) (Fin 2) ℝ}

/-- The current of a bond is the determinant of its two spins. -/
theorem bond_det (β : ℝ) (i : Fin 3) (x : Site) (σ : SpinConfiguration 2) :
    bond β i x σ = β * ((σ x).val 0 * (σ (x + Pi.single i 1)).val 1 -
      (σ x).val 1 * (σ (x + Pi.single i 1)).val 0) := by
  have h : ⟪Current.generator (σ x).val, (σ (x + Pi.single i 1)).val⟫_ℝ =
      (σ (x + Pi.single i 1)).val 0 * Current.generator (σ x).val 0 +
        (σ (x + Pi.single i 1)).val 1 * Current.generator (σ x).val 1 := Fin.sum_univ_two _
  change β * ⟪Current.generator (σ x).val, (σ (x + Pi.single i 1)).val⟫_ℝ = _
  rw [h, generator_zero, generator_one]
  ring

private def frame (hU : U.transpose * U = 1) : StatisticalMechanics.Cylinder.GroupO 2 :=
  ⟨U, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr hU⟩

private def turn (hU : U.transpose * U = 1) : SpinConfiguration 2 ≃ₜ SpinConfiguration 2 :=
  rotateConfig (orthogonal (frame hU))

private theorem turn_apply (hU : U.transpose * U = 1) (σ : SpinConfiguration 2) (x : Site)
    (i : Fin 2) : (turn hU σ x).val i = U i 0 * (σ x).val 0 + U i 1 * (σ x).val 1 :=
  Fin.sum_univ_two fun j => U i j * (σ x).val j

private theorem turn_zero (hU : U.transpose * U = 1) (σ : SpinConfiguration 2) (x : Site) :
    (turn hU σ x).val 0 = U 0 0 * (σ x).val 0 + U 0 1 * (σ x).val 1 := turn_apply hU σ x 0

private theorem turn_one (hU : U.transpose * U = 1) (σ : SpinConfiguration 2) (x : Site) :
    (turn hU σ x).val 1 = U 1 0 * (σ x).val 0 + U 1 1 * (σ x).val 1 := turn_apply hU σ x 1

private theorem det_sq (hU : U.transpose * U = 1) : U.det * U.det = 1 := by
  have h := congrArg Matrix.det hU
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h

private theorem observable_turn (hU : U.transpose * U = 1) (z : Spacing → Spacing)
    (b : Spacing) (l : Label) (x : Site) (σ : SpinConfiguration 2) :
    observable z b (internal U l) x (turn hU σ) = observable z b l x σ := by
  have hc (i j : Fin 2) : U 0 i * U 0 j + U 1 i * U 1 j = if i = j then 1 else 0 := by
    have h := congrFun (congrFun hU i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h
    exact h
  rcases l with v | ⟨⟨⟩, u⟩
  · have h₁ : (∑ i : Fin 2, U.mulVec v i * (turn hU σ x).val i) =
        U.mulVec v 0 * (turn hU σ x).val 0 + U.mulVec v 1 * (turn hU σ x).val 1 :=
      Fin.sum_univ_two _
    have h₂ : (∑ i : Fin 2, v i * (σ x).val i) = v 0 * (σ x).val 0 + v 1 * (σ x).val 1 :=
      Fin.sum_univ_two _
    change (z b).val * (∑ i : Fin 2, U.mulVec v i * (turn hU σ x).val i) =
      (z b).val * ∑ i : Fin 2, v i * (σ x).val i
    rw [h₁, h₂, turn_zero, turn_one, Matrix.mulVec_eq_sum, Fin.sum_univ_two]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.transpose_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    have h00 := hc 0 0
    have h01 := hc 0 1
    have h11 := hc 1 1
    simp only [ite_true, zero_ne_one, ite_false] at h00 h01 h11
    linear_combination (z b).val * (v 0 * (σ x).val 0 * h00 + v 1 * (σ x).val 1 * h11 +
      (v 0 * (σ x).val 1 + v 1 * (σ x).val 0) * h01)
  · have hb (i : Fin 3) : bond betaChi i x (turn hU σ) = U.det * bond betaChi i x σ := by
      rw [bond_det, bond_det, turn_zero, turn_zero, turn_one, turn_one, Matrix.det_fin_two]
      ring
    change b.val⁻¹ ^ 2 * ∑ i, (U.det • u) i * bond betaChi i x (turn hU σ) =
      b.val⁻¹ ^ 2 * ∑ i, u i * bond betaChi i x σ
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [hb, Pi.smul_apply, smul_eq_mul]
    linear_combination (u i * bond betaChi i x σ) * det_sq hU

/-- The free state is invariant, so every mixed correlation is. -/
theorem correlation_internal (hν : IsFreeBoundaryState betaChi ν) (hU : U.transpose * U = 1)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Label) (x : Fin n → Site) :
    latticeCorrelation ν (observable z) b (internal U ∘ l) x =
      latticeCorrelation ν (observable z) b l x := by
  have hr : ν.toMeasure.map (turn hU) = ν.toMeasure := by
    have h := congrArg ProbabilityMeasure.toMeasure (rotate_free (orthogonal (frame hU)) hν)
    rwa [rotateLaw, ProbabilityMeasure.toMeasure_map] at h
  have h := integral_map (μ := ν.toMeasure) (turn hU).measurable.aemeasurable
    (f := fun σ => ∏ i, observable z b ((internal U ∘ l) i) (x i) σ)
    (continuous_word z b (internal U ∘ l) x).aestronglyMeasurable
  rw [hr] at h
  refine h.trans (integral_congr_ae (.of_forall fun σ => ?_))
  exact Finset.prod_congr rfl fun i _ => observable_turn hU z b (l i) (x i) σ

/-- Every lattice limit is covariant under the orthogonal group. -/
theorem limit_symmetry (hν : IsFreeBoundaryState betaChi ν) (hH : IsLimit ν z a H)
    (ha : Vanishing a) (l : Fin n → Label) {x : Config 2 n} (hx : Function.Injective x)
    (hU : U.transpose * U = 1) : H n (internal U ∘ l) x = H n l x := by
  have hc := tendsto_cell ha (tendsto_const_nhds (x := x))
  have h₁ := hH.tendsto (internal U ∘ l) hx hc
  simp only [correlation_internal hν hU] at h₁
  exact tendsto_nhds_unique h₁ (hH.tendsto l hx hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
