module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Product

/-!
# Uniform estimates for a shrinking pair

The mutual edge of the two displaced spins costs at most two after
multiplication by the physical coordinate half-width raised to the
chosen exponent. The same estimate works for every integer radius,
including the innermost lattice layer.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}

namespace Slice

theorem half_width_le (t : Spacing) (j : Fin 3) (s : Bool) :
    let v := (Real.sqrt 2 * t.val) • faceDirection j s
    t.val ≤ ‖v + v‖ := by
  let v := (Real.sqrt 2 * t.val) • faceDirection j s
  have hne : (axes j).1 ≠ (axes j).2 :=
    (show ∀ j : Fin 3, (axes j).1 ≠ (axes j).2 by decide) j
  have hcoord : v (axes j).1 = t.val := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    simp [v, faceDirection, QFTInfra.CFT.axis, hne]
    field_simp
  refine le_trans ?_ (norm_le_pi_norm (v + v) (axes j).1)
  rw [Pi.add_apply, hcoord, Real.norm_eq_abs]
  exact (le_add_of_nonneg_right t.property.le).trans (le_abs_self _)

theorem scaled_charge (hp : 0 ≤ p) {t : Spacing} (ht : t.val ≤ 1)
    (j : Fin 3) (s : Bool) :
    let v := (Real.sqrt 2 * t.val) • faceDirection j s
    t.val ^ p * (1 + ‖v + v‖ ^ (-p)) ≤ 2 := by
  dsimp only
  rw [mul_add, mul_one]
  have h := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos t.property (half_width_le t j s) (neg_nonpos.mpr hp))
    (Real.rpow_nonneg t.property.le p)
  rw [← Real.rpow_add t.property, add_neg_cancel, Real.rpow_zero] at h
  exact (add_le_add (Real.rpow_le_one t.property.le ht hp) h).trans_eq (by norm_num)

end Slice

/-- The constant and small-width threshold work simultaneously for all
the integer widths, the six directions and both endpoint colors. -/
theorem magneticPair_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ R : ℕ+,
      ∀ (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2),
        ∀ᵐ Y : Config 2 (n+1), let v := (Real.sqrt 2 * t.val) • faceDirection j s
          |t.val ^ p * magneticPair ν z t R l j s i (indices (ratioMesh t R) Y)| ≤
            C * TwoPointRow.product p v Y := by
  obtain ⟨C, hC, he⟩ := spinMoment_weighted hν hS h hp (n+2)
  have hp' : 0 < p := by linarith [h.lower]
  refine ⟨C * 2, by positivity, ?_⟩
  filter_upwards [eventually_forall_le_atBot.mpr he,
    eventually_le_atBot (⟨1, one_pos⟩ : Spacing)] with t h0 ht R l j s i
  have hr : ratioMesh t R ≤ t :=
    mul_le_of_le_one_right t.property.le (inv_le_one_of_one_le₀ (by exact_mod_cast R.pos))
  let v := (Real.sqrt 2 * t.val) • faceDirection j s
  have hv : v ≠ 0 :=
    smul_ne_zero (mul_ne_zero (by positivity) t.property.ne') (faceDirection_ne_zero _ _)
  filter_upwards [ae_splitSites hv n] with Y hy
  have hb := h0 _ hr (Fin.cons i (Fin.cons i l)) (Insertion.pairConfig v (Y 0, Fin.tail Y)) hy
    (Slice.charge p v (Y 0) (Fin.tail Y))
    (Slice.one_le_charge p v _ _) (Slice.edge p v _ _)
  rw [Slice.prod_charge] at hb
  dsimp only
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg t.property.le p), magneticPair,
    indices, splitSites_translate]
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg t.property.le p)).trans ?_
  rw [mul_left_comm, ← mul_assoc (t.val ^ p), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Slice.scaled_charge hp'.le (t := t) ht j s) hC.le)
    (TwoPointRow.product_nonneg p v Y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
