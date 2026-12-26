module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Near
public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Diagonal
public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Result

/-! The common finite-volume upper bound in response/slice and response/gap.
The one-mark term uses the bound U on the product of the field and the
magnetization in H. The two-mark term uses only M on the enlarged band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold
open Susceptibility.Torus (frame)

def constant (N : ℕ+) (D : ℝ) : ℝ := nearConstant D (Torus.floor N D) + 8*D^2

theorem constant_pos (N : ℕ+) (D : ℝ) : 0 < constant N D :=
  add_pos_of_pos_of_nonneg (nearConstant_pos _ _) (by positivity)

theorem total_merge {C D X Y Z : ℝ} (hC : 0 ≤ C) (hxy : X ≤ Y) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    C * X + 8 * D^2 * Z ≤ (C + 8 * D^2) * (Y + Z) := by
  rw [mul_add (C + 8 * D^2)]
  exact add_le_add ((mul_le_mul_of_nonneg_left hxy hC).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hY))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hZ)

/-- The two profile estimates share one positive constant. This inequality
is stated before dividing by the volume. -/
theorem total_le {N : ℕ+} {D : ℝ} (G : Torus.Data N D) (L : Side)
    {f φ : ZMod L.val → ℝ} {H H' : Finset (Cube L)} {M U : ℝ} {n : ℕ}
    (hB : Path.Budget (frame G L) (fun x => f (x 0)))
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (hn : 2 ≤ n) (hL : 2*n ≤ L.val)
    (hφ : ∀ z, |φ (z+1) - φ z| ≤ 1)
    (hH : ∀ x : Cube L, ∀ z, φ (z+1) ≠ φ z → level (x 0-z) ≤ 3*n+2 → x ∈ H)
    (hH' : ∀ x ∈ H, ∀ y, radius (y-x) ≤ 1 → y ∈ H')
    (hM : ∀ x ∈ H', (frame G L).m (fun z => f (z 0)) x ≤ M)
    (hU : ∀ x ∈ H, f (x 0) * (frame G L).m (fun z => f (z 0)) x ≤ U)
    (hU0 : 0 ≤ U) :
    Turn.gap (frame G L) (fun z => f (z 0)) (gradient φ) ≤
    constant N D * ((n:ℝ)^2 * Fintype.card (Cube L) * U +
      M^2 * (∑ x, ∑ y, Scale.weight n (Kernel.lift (y-x)) * (frame G L).T (fun z => f (z 0)) x y) +
      ∑ x, ∑ y, if n < radius (y-x) then ((frame G L).T (fun z => f (z 0)) x y)^2 else 0) := by
  have hf' (x : Cube L) := hf (x 0)
  have hs := budget_near_le G hB (fun x => (hf' x).1) (Torus.floor_pos N D)
    (Torus.diagonal (frame G L) hf') hn hL zero_le_one hφ hH hH' hM hU
  rw [one_pow, mul_one] at hs
  apply (Turn.cut_radius G L (fun z => (hf z).1) (by omega : 0 < n) φ hφ).trans
  apply (add_le_add hs le_rfl).trans
  have hw (x : Cube L) : 0 ≤ ∑ y, weighted G (fun z => f (z 0)) n x y :=
    Finset.sum_nonneg fun y _ => weighted_nonneg _ _ _ _ _
  refine total_merge (nearConstant_pos _ _).le (add_le_add ?_ ?_) ?_ ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ _)) (sq_nonneg _)) hU0
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hw) (sq_nonneg _)
  · exact add_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => hw x))
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
