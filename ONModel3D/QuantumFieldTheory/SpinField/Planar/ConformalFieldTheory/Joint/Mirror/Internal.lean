module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Symmetry

/-!
# Internal orthogonal symmetry of the joint kernel

The free state is invariant under an orthogonal transformation of all
spins. The bond current takes its determinant and the local tensor does
not change.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror

open Critical NonGaussian Filter MeasureTheory Function
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open StatisticalMechanics.PhaseDiagram (rotateConfig rotateLaw rotate_free)
open StatisticalMechanics.Cylinder.Vacuum (orthogonal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : LocalTensor}
  {z : Spacing → Spacing} {G : Mixed} {n : ℕ} {R : Matrix (Fin 2) (Fin 2) ℝ}

private def turn (hR : R.transpose * R = 1) : SpinConfiguration 2 ≃ₜ SpinConfiguration 2 :=
  rotateConfig (orthogonal ⟨R, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr hR⟩)

private theorem turn_apply (hR : R.transpose * R = 1) (σ : SpinConfiguration 2) (x : Site)
    (i : Fin 2) : (turn hR σ x).val i = R i 0 * (σ x).val 0 + R i 1 * (σ x).val 1 :=
  Fin.sum_univ_two fun j => R i j * (σ x).val j

private theorem turn_zero (hR : R.transpose * R = 1) (σ : SpinConfiguration 2) (x : Site) :
    (turn hR σ x).val 0 = R 0 0 * (σ x).val 0 + R 0 1 * (σ x).val 1 := turn_apply hR σ x 0

private theorem turn_one (hR : R.transpose * R = 1) (σ : SpinConfiguration 2) (x : Site) :
    (turn hR σ x).val 1 = R 1 0 * (σ x).val 0 + R 1 1 * (σ x).val 1 := turn_apply hR σ x 1

private theorem observable_turn (hU : IsLocalTensor ν U) (hR : R.transpose * R = 1)
    (a : Spacing) (l : Label) (p : Site) (σ : SpinConfiguration 2) :
    observable z U a (internal R l) p (turn hR σ) = observable z U a l p σ := by
  have hc (i j : Fin 2) : R 0 i * R 0 j + R 1 i * R 1 j = if i = j then 1 else 0 := by
    have h := congrFun (congrFun hR i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h
    exact h
  rcases l with (v | ⟨⟨⟩, u⟩) | A
  · change (z a).val * (∑ i : Fin 2, R.mulVec v i * (turn hR σ p).val i) =
      (z a).val * ∑ i : Fin 2, v i * (σ p).val i
    have h₁ : (∑ i : Fin 2, R.mulVec v i * (turn hR σ p).val i) =
        R.mulVec v 0 * (turn hR σ p).val 0 + R.mulVec v 1 * (turn hR σ p).val 1 :=
      Fin.sum_univ_two _
    have h₂ : (∑ i : Fin 2, v i * (σ p).val i) = v 0 * (σ p).val 0 + v 1 * (σ p).val 1 :=
      Fin.sum_univ_two _
    rw [h₁, h₂, turn_zero, turn_one, Matrix.mulVec_eq_sum, Fin.sum_univ_two]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.transpose_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    have h00 := hc 0 0
    have h01 := hc 0 1
    have h11 := hc 1 1
    simp only [ite_true, zero_ne_one, ite_false] at h00 h01 h11
    linear_combination (z a).val * (v 0 * (σ p).val 0 * h00 + v 1 * (σ p).val 1 * h11 +
      (v 0 * (σ p).val 1 + v 1 * (σ p).val 0) * h01)
  · have hd : R.det * R.det = 1 := by
      have h := congrArg Matrix.det hR
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have hb (i : Fin 3) : Current.bond betaChi i p (turn hR σ) =
        R.det * Current.bond betaChi i p σ := by
      rw [Current.Assembly.bond_det, Current.Assembly.bond_det, turn_zero, turn_zero,
        turn_one, turn_one, Matrix.det_fin_two]
      ring
    change a.val⁻¹ ^ 2 * (∑ i, (R.det * u i) * Current.bond betaChi i p (turn hR σ)) =
      a.val⁻¹ ^ 2 * ∑ i, u i * Current.bond betaChi i p σ
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [hb]
    linear_combination (u i * Current.bond betaChi i p σ) * hd
  · change a.val⁻¹ ^ 3 * (∑ i, ∑ j, A i j * U (fun x => turn hR σ (p + x)) i j) =
      a.val⁻¹ ^ 3 * ∑ i, ∑ j, A i j * U (fun x => σ (p + x)) i j
    rw [hU.internal (orthogonal ⟨R, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr hR⟩)
      (fun x => σ (p + x)) (fun x => turn hR σ (p + x)) fun x => rfl]

/-- An internal orthogonal transformation leaves every lattice word unchanged. -/
theorem word_internal (hν : IsFreeBoundaryState betaChi ν) (hU : IsLocalTensor ν U)
    (hR : R.transpose * R = 1) (a : Spacing) (l : Fin n → Label) (p : Fin n → Site) :
    latticeCorrelation ν (observable z U) a (internal R ∘ l) p =
      latticeCorrelation ν (observable z U) a l p := by
  have hr : ν.toMeasure.map (turn hR) = ν.toMeasure := by
    have h := congrArg ProbabilityMeasure.toMeasure (rotate_free
      (orthogonal ⟨R, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr hR⟩) hν)
    rwa [rotateLaw, ProbabilityMeasure.toMeasure_map] at h
  have h := integral_map (μ := ν.toMeasure) (turn hR).measurable.aemeasurable
    (f := fun σ => ∏ i, observable z U a ((internal R ∘ l) i) (p i) σ)
    (word_measurable hU z a (internal R ∘ l) p).aestronglyMeasurable
  rw [hr] at h
  refine h.trans (integral_congr_ae (.of_forall fun σ => ?_))
  exact Finset.prod_congr rfl fun i _ => observable_turn hU hR a (l i) (p i) σ

theorem internal_symmetry (hν : IsFreeBoundaryState betaChi ν) (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (hR : R.transpose * R = 1) : G n (internal R ∘ l) x = G n l x :=
  tendsto_nhds_unique (word_tendsto hG (internal R ∘ l) hx)
    ((word_tendsto hG l hx).congr fun a => (word_internal hν hU hR a l _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror
end
