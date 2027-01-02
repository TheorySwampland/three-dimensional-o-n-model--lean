module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Inverse
import Mathlib.Tactic.Ring

/-! Rotate the two measured matrices on both ends, apply the inverse
difference identity and only then multiply the two series. The estimate
is linear in the raw rotation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset WordJet PowerSeries
open Meet.Graph (Entries inverse_difference)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ] {k : ℕ} {P K E : ℝ}
    {A B D : Matrix κ κ Direction} {T : Matrix κ κ ℝ}

def changePrice (κ : Type) [Fintype κ] (k : ℕ) (K P : ℝ) :=
  let d := (Fintype.card κ:ℝ)
  let u := dualPrice κ k K P
  d*u + d*(P*(d*(u*(d*u))))

theorem product_error (hT : T * Tᵀ = 1) (ht : ∀ i j, |T i j| ≤ 1)
    (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hD : D * B = 1) (hd : Entries realNorm (D.map (coeff 0)) K)
    (ha : Entries (testNorm k 1) A P) (hb : Entries (testNorm k 1) B P)
    (h₁ : Entries (testNorm k 1) (conjugate T A - A) E)
    (h₂ : Entries (testNorm k 1) (conjugate T B - B) E) :
    Entries (testNorm k 1) (conjugate T (A*D) - A*D) (changePrice κ k K P * E) := by
  obtain ⟨hu,hv⟩ := dual_bound hK hP hD hd hb ht
  have h : conjugate T B * conjugate T D = 1 := by
    rw [← conjugate_mul hT,mul_eq_one_comm.mp hD,conjugate_one hT]
  have hx := inverse_difference h hD hu hv h₂
  have he : conjugate T (A*D) - A*D =
      (conjugate T A - A) * conjugate T D + A * (conjugate T D - D) := by
    rw [conjugate_mul hT,sub_mul,mul_sub,sub_add_sub_cancel]
  rw [he]
  have he' : ∀ i j, testNorm k 1 ((A * (conjugate T D - D)) i j) =
      testNorm k 1 ((A * (D - conjugate T D)) i j) := by
    intro i j
    rw [← neg_sub D,Matrix.mul_neg,Matrix.neg_apply,map_neg_eq_map]
  intro i j
  rw [Matrix.add_apply]
  refine (map_add_le_add _ _ _).trans ?_
  rw [he']
  exact (add_le_add (h₁.mul hv i j) (ha.mul hx i j)).trans_eq (by unfold changePrice; ring)

theorem test_coefficient {z : Direction} {i : ℕ} (hi : i ≤ k) :
    |coeff i z| ≤ testNorm k 1 z := by
  simpa only [realNorm_eq,abs_one,one_pow,mul_one] using coeff_le_radius realNorm k 1 hi z

theorem read_error {i : ℕ} (hi : i ≤ k)
    (h : Entries (testNorm k 1) (conjugate T A - A) E) (a b : κ) :
    |(turned T (A.map (coeff i)) - A.map (coeff i)) a b| ≤ E := by
  have hh := (test_coefficient hi).trans (h a b)
  rw [Matrix.sub_apply,map_sub] at hh
  rw [← coefficient_conjugate]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
