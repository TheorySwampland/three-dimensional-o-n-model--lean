module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Value

/-!
# Bonds with the same center as a pair

The average of two parallel bonds, one at each end, is odd under the
inversion which exchanges the ends. Subtracting such averages from the
pair keeps this symmetry exact on the lattice.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement.Posterior (Costs costs)
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction push_prediction)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → move
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The oriented area of two spins. -/
def cross (u v : Spin 2) : ℝ := u.val 0 * v.val 1 - u.val 1 * v.val 0

theorem cross_comm (u v : Spin 2) : cross u v = -cross v u := by
  unfold cross
  ring

theorem pair_cross (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site)
    (σ : SpinConfiguration 2) : pair ν ξ 0 σ = factor ν ξ * cross (σ 0) (σ ξ) := by
  rw [pair_eq]
  rfl

theorem atom_cross (i : Fin 3) (σ : SpinConfiguration 2) :
    atom i σ = betaChi * cross (σ 0) (σ (Pi.single i 1)) := by
  change betaChi * inner ℝ (Current.generator (σ 0).val) (σ (0 + Pi.single i 1)).val = _
  rw [zero_add]
  congr 1
  have hg (v : SpinSpace 2) : Current.generator v =
      v 0 • EuclideanSpace.single 1 1 - v 1 • EuclideanSpace.single 0 1 := rfl
  rw [hg, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  rfl

/-- The determinant character of the internal orthogonal group. -/
def Determinant (X : Observable) : Prop :=
  ∀ U : Matrix (Fin 2) (Fin 2) ℝ, U.transpose * U = 1 → ∀ σ τ : SpinConfiguration 2,
    (∀ x i, (τ x).val i = ∑ j, U i j * (σ x).val j) → X τ = U.det * X σ

theorem cross_det {U : Matrix (Fin 2) (Fin 2) ℝ} {σ τ : SpinConfiguration 2}
    (h : ∀ x i, (τ x).val i = ∑ j, U i j * (σ x).val j) (x y : Site) :
    cross (τ x) (τ y) = U.det * cross (σ x) (σ y) := by
  have h₀ (x : Site) : (τ x).val 0 = U 0 0 * (σ x).val 0 + U 0 1 * (σ x).val 1 :=
    (h x 0).trans (Fin.sum_univ_two _)
  have h₁ (x : Site) : (τ x).val 1 = U 1 0 * (σ x).val 0 + U 1 1 * (σ x).val 1 :=
    (h x 1).trans (Fin.sum_univ_two _)
  simp only [cross, h₀, h₁, Matrix.det_fin_two]
  ring

theorem Determinant.smul {X : Observable} (h : Determinant X) (c : ℝ) : Determinant (c • X) := by
  intro U hU σ τ hs
  rw [Pi.smul_apply, Pi.smul_apply, h U hU σ τ hs, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- Two parallel bonds placed symmetrically at the ends of a pair. -/
def middle (ξ : Site) (i : Fin 3) : Observable :=
  (1 / 2 : ℝ) • (atom i + fun σ => atom i (move (ξ - Pi.single i 1) σ))

/-- The symmetric bonds contracted with a vector. -/
def centered (ξ : Site) (t : Point 2) : Observable := ∑ i, t i • middle ξ i

/-- A pair minus a multiple of the current with the same center. -/
def residual (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site) (t : Point 2) :
    Observable := pair ν ξ 0 - centered ξ t

theorem middle_cross (ξ : Site) (i : Fin 3) (σ : SpinConfiguration 2) :
    middle ξ i σ = betaChi / 2 * (cross (σ 0) (σ (Pi.single i 1)) +
      cross (σ (ξ - Pi.single i 1)) (σ ξ)) := by
  have h : middle ξ i σ = 1 / 2 * (atom i σ + atom i (move (ξ - Pi.single i 1) σ)) := rfl
  rw [h, atom_cross, atom_cross]
  simp only [move, add_zero, sub_add_cancel]
  ring

theorem residual_apply (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site) (t : Point 2)
    (σ : SpinConfiguration 2) :
    residual ν ξ t σ = pair ν ξ 0 σ - ∑ i, t i * middle ξ i σ := by
  simp only [residual, centered, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem residual_zero (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site) :
    residual ν ξ 0 = pair ν ξ 0 := by
  funext σ
  simp [residual_apply]

theorem residual_add (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site)
    (t τ : Point 2) : residual ν ξ (t + τ) = residual ν ξ t - centered ξ τ := by
  funext σ
  simp only [residual, centered, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  ring

theorem residual_determinant (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site)
    (t : Point 2) : Determinant (residual ν ξ t) := by
  intro U _ σ τ h
  simp only [residual_apply, pair_cross, middle_cross, cross_det h]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- Inversion about the common center changes the sign. -/
theorem residual_reflect (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site)
    (t : Point 2) (σ : SpinConfiguration 2) :
    residual ν ξ t (σ ∘ Neg.neg) = -residual ν ξ t (move (-ξ) σ) := by
  have hm (i : Fin 3) : middle ξ i (σ ∘ Neg.neg) = -middle ξ i (move (-ξ) σ) := by
    simp only [middle_cross, Function.comp_apply, move, neg_zero, add_zero, neg_sub,
      neg_add_cancel, show -ξ + (ξ - Pi.single i 1) = -Pi.single i 1 by abel,
      show -ξ + Pi.single i 1 = Pi.single i 1 - ξ by abel]
    rw [cross_comm (σ 0), cross_comm (σ (Pi.single i 1 - ξ))]
    ring
  simp only [residual_apply, hm, pair_cross, Function.comp_apply, move, neg_zero, add_zero,
    neg_add_cancel]
  rw [cross_comm (σ 0)]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
