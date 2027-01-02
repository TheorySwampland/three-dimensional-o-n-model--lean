module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Difference
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Perturb the scaled bridge and the Gram matrix before forming the product. Each formal inverse uses its own measured constant-term bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction

open Network Finset PowerSeries WordJet
open Meet.Graph (Entries inverse_difference)
open Reconcile.Projection (changePrice)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ]
    {A B D U V Z : Matrix κ κ Direction} {P K E : ℝ} {k : ℕ}

omit [Fintype κ] in
theorem enlarged (hv : Entries (testNorm k 1) (V-B) E)
    (hb : Entries (testNorm k 1) B P) (hE : E ≤ 1) :
    Entries (testNorm k 1) V (P+1) := by
  intro i j
  have he := (hv i j).trans hE
  rw [Matrix.sub_apply] at he
  rw [← sub_add_cancel (V i j) (B i j)]
  exact ((map_add_le_add ..).trans (add_le_add he (hb i j))).trans_eq (add_comm ..)

theorem product (hd : D*B = 1) (hz : V*Z = 1)
    (hD : Entries realNorm (D.map (coeff 0)) K)
    (hZ : Entries realNorm (Z.map (coeff 0)) 5)
    (hA : Entries (testNorm k 1) A P) (hB : Entries (testNorm k 1) B P)
    (hu : Entries (testNorm k 1) (U-A) E) (hv : Entries (testNorm k 1) (V-B) E)
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hE : E ≤ 1) :
    Entries (testNorm k 1) (U*Z-A*D) (changePrice κ k (K+5) (P+1) * E) := by
  have hr : 0 ≤ K+5 := by positivity
  have hs : 0 ≤ P+1 := by positivity
  have hd' : Entries realNorm (D.map (coeff 0)) (K+5) :=
    fun i j => (hD i j).trans (le_add_of_nonneg_right (by norm_num))
  have hz' : Entries realNorm (Z.map (coeff 0)) (K+5) :=
    fun i j => (hZ i j).trans (le_add_of_nonneg_left hK)
  have ha : Entries (testNorm k 1) A (P+1) :=
    fun i j => (hA i j).trans (le_add_of_nonneg_right zero_le_one)
  have hb : Entries (testNorm k 1) B (P+1) :=
    fun i j => (hB i j).trans (le_add_of_nonneg_right zero_le_one)
  have ht : ∀ i j, |(0 : Matrix κ κ ℝ) i j| ≤ 1 := by simp
  have h₁ := (Projection.dual_bound hr hs hd hd' hb ht).1
  have h₂ := (Projection.dual_bound hr hs (mul_eq_one_comm.mp hz) hz' (enlarged hv hB hE) ht).1
  have h₃ := inverse_difference hz hd h₁ h₂ hv
  have he : U*Z-A*D = (U-A)*Z + A*(Z-D) := by
    rw [sub_mul,mul_sub,sub_add_sub_cancel]
  rw [he]
  intro i j
  have hh := ha.mul h₃ i j
  rw [← neg_sub Z,Matrix.mul_neg,Matrix.neg_apply,map_neg_eq_map] at hh
  rw [Matrix.add_apply]
  exact ((map_add_le_add ..).trans (add_le_add (hu.mul h₂ i j) hh)).trans_eq
    (by unfold changePrice; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction
end
