module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Cost
public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Polar

/-! The short-time contribution in response/gap (10), before comparing the
perturbed kernel with the homogeneous one. The endpoint and marked-visit
bounds may be imposed only in the indicated bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold
open Susceptibility.Torus (frame)

def nearConstant (D c₀ : ℝ) : ℝ := 88 * (1 + |196 * Path.bound D c₀|)

theorem nearConstant_pos (D c₀ : ℝ) : 0 < nearConstant D c₀ := by
  unfold nearConstant
  positivity

theorem near_merge {X U Z Y D c₀ A : ℝ} (hX : 0 ≤ X) (hU : X ≤ U)
    (hY : 0 ≤ Y) (hZ : Z ≤ 196 * Path.bound D c₀ * Y) :
    88 * A^2 * (X + Z) ≤ nearConstant D c₀ * A^2 * (U + Y) := by
  have h₁ : X ≤ (1 + |196 * Path.bound D c₀|) * U :=
    hU.trans (le_mul_of_one_le_left (hX.trans hU) (le_add_of_nonneg_right (abs_nonneg _)))
  have h₂ : Z ≤ (1 + |196 * Path.bound D c₀|) * Y :=
    hZ.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) hY)
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 88*A^2)).trans
  unfold nearConstant
  exact le_of_eq (by ring)

variable {N : ℕ+} {D c₀ M U A : ℝ} {L : Side} {n : ℕ} {H H' : Finset (Cube L)}
  {f : Cube L → ℝ} {φ : ZMod L.val → ℝ} (G : Torus.Data N D)

theorem budget_near_le (hB : Path.Budget (frame G L) f) (hf : 0 ≤ f)
    (hc : 0 < c₀) (hdiag : ∀ x, c₀ ≤ (frame G L).T f x x)
    (hn : 2 ≤ n) (hL : 2*n ≤ L.val) (hA : 0 ≤ A)
    (hφ : ∀ z, |φ (z+1) - φ z| ≤ A)
    (hH : ∀ x : Cube L, ∀ z, φ (z+1) ≠ φ z → level (x 0-z) ≤ 3*n+2 → x ∈ H)
    (hH' : ∀ x ∈ H, ∀ y, radius (y-x) ≤ 1 → y ∈ H')
    (hM : ∀ x ∈ H', (frame G L).m f x ≤ M)
    (hU : ∀ x ∈ H, f x * (frame G L).m f x ≤ U) :
    (∑ d, Turn.polar (frame G L) f (mask (a n) d φ) (mask (c n) d φ)) / mass L.val n ≤
      nearConstant D c₀ * A^2 * ((n : ℝ)^2 * H.card * U +
        M^2 * ∑ x ∈ H', ∑ y, Scale.weight n (Kernel.lift (y-x)) * (frame G L).T f x y) := by
  have hn' : 0 < n := by omega
  apply (polar_le G hB hn' hL (show Band n A H φ from ⟨hA, hφ, hH⟩)).trans
  refine near_merge ?_ ?_ ?_ (mark_sum_le G hB hc hdiag hn' hH' hM)
  · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hf x) (Probe.m_nonneg _ hf x))
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (Finset.sum_le_sum hU).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => weighted_nonneg G f n x y)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
