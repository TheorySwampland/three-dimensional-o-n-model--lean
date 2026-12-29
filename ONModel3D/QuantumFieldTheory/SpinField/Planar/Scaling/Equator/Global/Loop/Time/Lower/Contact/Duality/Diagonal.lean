module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Path.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Glue
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Glue
import Mathlib.Tactic.Ring

/-! Pairing the one-sided cut labels yields diagonal weights on the doubled board. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side

open Matrix
open NonGaussian (betaChi)
open Light.Slab
open Recovery.Plane.Balance.Heat.Board
open scoped Classical Kronecker

variable {X : Type} [Fintype X] (d : Double X) (n : ℕ)

/-- The inactive column sums both ports. An active column leaves the marked port fixed. -/
def coreWeight : Option (d.Ports n 1 × d.Ports n 1) → d.SpinTable n × d.SpinTable n → ℝ
  | none, u => (d.diagonal n u)^2
  | some (i,j), u =>
    d.weight n u.1 * d.weight n u.2 *
      Kernel.vertical betaChi (Angular.canonical n) (u.1 ∘ d.bind 0) (u.2 ∘ d.bind 0) *
      Layer.legs n (u.1 ∘ d.bind 1) i * Layer.legs n (u.2 ∘ d.bind 1) j

private theorem real_star {J : Type*} (M : Matrix J J ℝ) :
    (M.map Complex.ofReal).map (starRingEnd ℂ) = M.map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, Complex.conj_ofReal]

theorem cap_eq :
    doubledCap (capMatrix d n) = (Matrix.diagonal (d.diagonal n)).map Complex.ofReal := by
  simp only [doubledCap, capMatrix, real_star]
  rw [diagonal_tensor_sum (cap d n) (cap d n)]
  congr 2
  funext u
  exact cap_pair d n u.1 u.2

theorem slice_pair (u v : d.SpinTable n) :
    (∑ r, slice d n r u * slice d n r v) = coreWeight d n none (u,v) := by
  rw [coreWeight, ← d.weight_eq n u v, Finset.mul_sum]
  exact Finset.sum_congr (by ext; simp) fun r _ =>
    mul_mul_mul_comm (d.weight n u) _ (d.weight n v) _

theorem slice_marked (i j : d.Ports n 1) (u v : d.SpinTable n) :
    (∑ r, slice d n (i,r) u * slice d n (j,r) v) = coreWeight d n (some (i,j)) (u,v) := by
  rw [coreWeight, ← Layer.legs_eq]
  simp only [Finset.sum_mul, Finset.mul_sum, slice, Layer.openLegs]
  exact Finset.sum_congr (by ext; simp) fun r _ => by ring

theorem core_eq (p : Option (d.Ports n 1 × d.Ports n 1)) :
    flagged (sliceMatrix d n) p = (Matrix.diagonal (coreWeight d n p)).map Complex.ofReal := by
  cases p with
  | none =>
    simp only [flagged, doubledCap, sliceMatrix, real_star]
    rw [diagonal_tensor_sum (slice d n) (slice d n)]
    congr 2
    funext u
    exact slice_pair d n u.1 u.2
  | some p =>
    rcases p with ⟨i,j⟩
    simp only [flagged, sliceMatrix, real_star]
    rw [diagonal_tensor_sum (fun r => slice d n (i,r)) (fun r => slice d n (j,r))]
    congr 2
    funext u
    exact slice_marked d n i j u.1 u.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side
end
