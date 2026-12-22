module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Macro.Basic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Panel

/-! Moving a mixed insertion off the first axis costs one coordinate
mirror and two diagonal mirrors. Each step increases the observation
radius only by the distance the origin moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Macro

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection diagonalReflection signedPermutation)
open Charge (latticeFold lattice_axis lattice_diagonal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s : ℕ}

private theorem mirror_box (n : Normal) {k : ℤ} (hk : 0 ≤ k) (hs : k ≤ s)
    {x : Site} (hx : x ∈ box r) : n.mirror k x ∈ box (r+s) := by
  rw [Critical.mem_box_norm, ← dist_zero_right, Nat.cast_add]
  refine (dist_triangle _ (n.mirror k 0) _).trans ?_
  rw [(n.mirror_isometry k).dist_eq, dist_zero_right, dist_comm, n.dist_mirror, map_zero,
    Int.cast_zero, sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ k by exact_mod_cast hk)]
  exact add_le_add (Critical.mem_box_norm.mp hx) (by exact_mod_cast hs)

private theorem move (hν : IsFreeBoundaryState betaChi ν) (n : Normal) {k : ℤ}
    (hL : (latticeFold n k).Lattice) (x : Site)
    (hc : (latticeFold n k).commonSide 0 x) (hk : 0 ≤ k) (hs : k ≤ s) (r : ℕ) :
    block ν r 0 (n.mirror k x) ≤ 4 * block ν (r+s) 0 x := by
  apply step hν x (n.mirror_involutive k).injective (Nat.le_add_right _ _)
    (fun _ hz => mirror_box n hk hs hz)
  intro i j
  have h := Charge.mirrorSum_le _ hL Threshold.betaChi_pos.le hν
    (.inr rfl) (.inr rfl) hc (some i) (some j)
  simpa only [Charge.mirrorSum, Charge.pairReading, Bridge.Position.insertion_apply,
    Option.map_some, Bridge.Position.value, panel, mixed, latticeFold] using h

private theorem shrink (hν : IsFreeBoundaryState betaChi ν) {u l : ℕ} (hu : u ≤ l) (r : ℕ) :
    block ν r 0 (Pi.single 0 (l : ℤ)) ≤ 4 * block ν (r+2*l) 0 (Pi.single 0 (u : ℤ)) := by
  let y : Site := Pi.single 0 (u : ℤ)
  have h := move (s := 2*l) hν _ (lattice_axis 0 ((l : ℤ)+u)) y
    (by simp only [Bridge.Position.Fold.commonSide,latticeFold,Pi.zero_apply,Normal.axis_ht,
          y,Pi.single_eq_same]; omega)
    (by omega) (by omega) r
  have he : axisReflection 0 ((l : ℤ)+u) y = Pi.single 0 (l : ℤ) := by
    funext i
    by_cases hi : i = 0 <;> simp [axisReflection,y,hi]
  rw [Normal.axis_mirror, he] at h
  exact h

private theorem split (hν : IsFreeBoundaryState betaChi ν) (j : Fin 3)
    (hj : 0 ≠ j) (x : Site) (h₀ : 0 ≤ x 0) (hx : 0 ≤ x j) (hl : x 0 ≤ s) (r : ℕ) :
    block ν r 0 (diagonalReflection 0 j (-1) (x 0) x) ≤ 4 * block ν (r+s) 0 x := by
  rw [← Normal.diag_mirror 0 j hj (-1) (.inr rfl)]
  apply move hν _ (lattice_diagonal 0 j hj (-1) (.inr rfl) _) x _ h₀ hl
  simp only [Bridge.Position.Fold.commonSide,latticeFold,Pi.zero_apply,Normal.diag_ht]
  omega

private theorem restore_sign (hν : IsFreeBoundaryState betaChi ν) (x : Site) (r : ℕ) :
    block ν r 0 (fun i => |x i|) ≤ block ν r 0 x := by
  let ε : Fin 3 → ℤ := fun i => if 0 ≤ x i then 1 else -1
  have he : signedPermutation (Equiv.refl _) ε (fun i => |x i|) = x := by
    funext i
    simp only [signedPermutation, Equiv.refl_apply, ε]
    split
    · rename_i h; rw [abs_of_nonneg h, one_mul]
    · rename_i h; rw [abs_of_neg (lt_of_not_ge h), neg_one_mul, neg_neg]
  have h := cubic hν (Equiv.refl _) ε (by intro i; unfold ε; split <;> simp) r
    (fun i => |x i|)
  rwa [he] at h

theorem axis_block (hν : IsFreeBoundaryState betaChi ν) {l : ℕ} {x : Site}
    (hx : (∑ i, (x i).natAbs) ≤ l) (r : ℕ) :
    block ν r 0 (Pi.single 0 (l : ℤ)) ≤ 64 * block ν (r+4*l) 0 x := by
  let y : Site := fun i => |x i|
  let z := diagonalReflection 0 1 (-1) (y 0) y
  have hz : z 0 = |x 0| + |x 1| := by simp [z,y,diagonalReflection]
  have he : diagonalReflection 0 2 (-1) (z 0) z =
      Pi.single 0 ((∑ i, (x i).natAbs : ℕ) : ℤ) := by
    funext i
    fin_cases i <;> simp [z,y,diagonalReflection,Fin.sum_univ_three]
  have hl := shrink hν hx r
  rw [Fin.sum_univ_three] at hx
  have h₂ := split (s := l) hν 2 (by decide) z (by rw [hz]; positivity)
    (by simp [z,y,diagonalReflection]) (by rw [hz, ← Int.natCast_natAbs, ← Int.natCast_natAbs]; omega) (r+2*l)
  rw [he] at h₂
  have h₁ := split (s := l) hν 1 (by decide) y (abs_nonneg _) (abs_nonneg _)
    (by change |x 0| ≤ _; rw [← Int.natCast_natAbs]; omega) (r+2*l+l)
  change block ν (r+2*l+l) 0 z ≤ 4 * block ν (r+2*l+l+l) 0 y at h₁
  rw [show r+2*l+l+l = r+4*l by omega] at h₁
  exact hl.trans ((mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left
      (h₁.trans (mul_le_mul_of_nonneg_left (restore_sign hν x _) (by norm_num)))
        (by norm_num))) (by norm_num)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Macro
end
