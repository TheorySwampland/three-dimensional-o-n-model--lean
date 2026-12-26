module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Column

/-! The block covariance and the scalar majorant. Resolving the latent
space into coordinate axes represents one Gaussian column as the sum
of its scalar directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Large.Wick
open Stiffness.Predict (dot read lifted lift avg rms state Bessel Fits coordinate)
open scoped ComplexConjugate

variable {τ κ Ω : Type*} [Fintype κ]

/-- Scalar covariance paying for each cross edge. -/
def price (L : List (Column τ κ)) := blend (L.map Column.radius)

/-- The full anisotropic covariance from the same list of columns. -/
def kernel (L : List (Column τ κ)) (s t : τ × κ) :=
  (L.map fun y => ∑ m, y.map s.1 s.2 m * y.map t.1 t.2 m).sum

theorem price_nonneg (L : List (Column τ κ)) (a b : τ) : 0 ≤ price L a b := by
  refine blend_nonneg ?_ a b
  intro r hr
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
  exact y.nonneg

theorem price_cons (y : Column τ κ) (L : List (Column τ κ)) (a b : τ) :
    price (y :: L) a b = price L a b + y.radius a * y.radius b := by
  simp only [price, List.map_cons, blend]

theorem kernel_comm (L : List (Column τ κ)) (s t : τ × κ) :
    kernel L s t = kernel L t s := by
  simp only [kernel, mul_comm (Column.map _ s.1 s.2 _)]

def cross (ζ : Ω → τ → κ → ℝ) (L : List (Column τ κ)) (σ : Ω) (a b : τ) :=
  ∑ k, ∑ l, ζ σ a k * kernel L (a,k) (b,l) * ζ σ b l

def piece (ζ : Ω → τ → κ → ℝ) (y : Column τ κ) (F : List (κ → ℝ)) (σ : Ω) (a b : τ) :=
  (F.map fun f => read (ζ σ) (y.image f) a * read (ζ σ) (y.image f) b).sum

variable {ζ : Ω → τ → κ → ℝ}

theorem cross_comm (L : List (Column τ κ)) (σ : Ω) (a b : τ) :
    cross ζ L σ a b = cross ζ L σ b a := by
  rw [cross, cross, sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [kernel_comm]
  ring

theorem piece_comm (y : Column τ κ) (F : List (κ → ℝ)) (σ : Ω) (a b : τ) :
    piece ζ y F σ a b = piece ζ y F σ b a := by
  simp only [piece, mul_comm (read _ _ a)]

theorem piece_cons (y : Column τ κ) (f : κ → ℝ) (F : List (κ → ℝ)) (σ : Ω) (a b : τ) :
    piece ζ y (f :: F) σ a b = piece ζ y F σ a b +
      read (ζ σ) (y.image f) a * read (ζ σ) (y.image f) b := by
  simp only [piece, List.map_cons, List.sum_cons, add_comm]

theorem cross_nil : cross ζ [] = fun _ _ _ => 0 := by
  funext σ a b
  simp [cross, kernel]

open Stiffness.Predict (axes sum_axes)

theorem piece_axes [DecidableEq κ] (y : Column τ κ) (σ : Ω) (a b : τ) :
    piece ζ y (axes κ) σ a b =
      ∑ k, ∑ l, ζ σ a k * (∑ m, y.map a k m * y.map b l m) * ζ σ b l := by
  rw [piece, sum_axes]
  simp only [Stiffness.Predict.read, Column.image_single, sum_mul, mul_sum]
  conv_lhs => arg 2; ext m; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring

theorem cross_cons [DecidableEq κ] (y : Column τ κ) (L : List (Column τ κ)) :
    cross ζ (y :: L) = fun σ a b => cross ζ L σ a b + piece ζ y (axes κ) σ a b := by
  funext σ a b
  rw [piece_axes]
  simp only [cross, kernel, List.map_cons, List.sum_cons, mul_add, add_mul, sum_add_distrib]
  exact add_comm _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
