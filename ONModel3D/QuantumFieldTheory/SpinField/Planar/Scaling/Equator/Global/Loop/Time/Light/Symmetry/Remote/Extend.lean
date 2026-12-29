module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Product
import Mathlib.Tactic.Linarith

/-! # Extending uniform matrix coefficient bounds from simple tensors -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open Lower.Splitting (Product pair total_pair)
open Filter
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι J : Type*} {F : Filter ι} {S : ι → Set J}

private theorem total_testing (φ : J → Product H → ℂ)
    (ha : ∀ A x y, φ A (x+y) = φ A x+φ A y) {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ i, ∀ A ∈ S i, ∀ x y, ‖φ A x-φ A y‖ ≤ C * dist x y)
    (hp : ∀ a b : H, ∀ ε > (0 : ℝ), ∀ᶠ i in F, ∀ A ∈ S i, ‖φ A (pair a b)‖ ≤ ε)
    (x : Product H) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ A ∈ S i, ‖φ A x‖ ≤ ε := by
  let P (x : Product H) : Prop :=
    ∀ ε > (0 : ℝ), ∀ᶠ i in F, ∀ A ∈ S i, ‖φ A x‖ ≤ ε
  have hclosed : IsClosed {x | P x} := by
    apply closure_subset_iff_isClosed.mp
    intro x hx ε hε
    have hc : 0 < 2*(C+1) := by linarith
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (ε/(2*(C+1))) (div_pos hε hc)
    have hdist : C * dist x y ≤ ε/2 := by
      have h := (lt_div_iff₀ hc).mp hd
      nlinarith only [h, dist_nonneg (x := x) (y := y)]
    filter_upwards [(show P y from hy) (ε/2) (half_pos hε)] with i hi A hA
    calc
      ‖φ A x‖ = ‖(φ A x-φ A y)+φ A y‖ := by rw [sub_add_cancel]
      _ ≤ ‖φ A x-φ A y‖ + ‖φ A y‖ := norm_add_le _ _
      _ ≤ ε/2 + ε/2 := add_le_add ((hlip i A hA x y).trans hdist) (hi A hA)
      _ = ε := add_halves ε
  have hadd (a b : Product H) (ha' : P a) (hb' : P b) : P (a+b) := by
    intro ε hε
    filter_upwards [ha' (ε/2) (half_pos hε), hb' (ε/2) (half_pos hε)] with i hi hj A hA
    rw [ha]
    exact (norm_add_le _ _).trans ((add_le_add (hi A hA) (hj A hA)).trans_eq (add_halves ε))
  exact total_pair hclosed hadd hp x ε hε

/-- Uniform convergence of matrix coefficients on two simple tensors
extends to arbitrary vectors for a uniformly norm-bounded family. -/
theorem uniform_pair {S : ι → Set (Product H →L[ℂ] Product H)} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ∀ A ∈ S i, ‖A‖ ≤ C)
    (hp : ∀ a b c d : H, ∀ ε > (0 : ℝ), ∀ᶠ i in F, ∀ A ∈ S i,
      ‖⟪pair a b,A (pair c d)⟫_ℂ‖ ≤ ε)
    (x y : Product H) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ A ∈ S i, ‖⟪x,A y⟫_ℂ‖ ≤ ε := by
  have left (c d : H) :
      ∀ x : Product H, ∀ ε > (0 : ℝ), ∀ᶠ i in F, ∀ A ∈ S i, ‖⟪x,A (pair c d)⟫_ℂ‖ ≤ ε := by
    refine total_testing (F := F) (S := S) (C := C * ‖pair c d‖)
      (fun A x => ⟪x,A (pair c d)⟫_ℂ) (fun A a b => inner_add_left a b (A (pair c d)))
      (mul_nonneg hC (norm_nonneg _)) ?_ (fun a b => hp a b c d)
    intro i A hA x y
    rw [← inner_sub_left, dist_eq_norm, mul_comm (C * ‖pair c d‖)]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le (hb i A hA) _) (norm_nonneg _))
  refine total_testing (F := F) (S := S) (C := ‖x‖ * C)
    (fun A y => ⟪x,A y⟫_ℂ) (fun A a b => by rw [map_add,inner_add_right])
    (mul_nonneg (norm_nonneg x) hC) ?_ (fun c d => left c d x) y ε hε
  intro i A hA a b
  rw [← inner_sub_right, ← map_sub, dist_eq_norm, mul_assoc]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le (hb i A hA) _) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
