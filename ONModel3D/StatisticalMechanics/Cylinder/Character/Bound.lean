module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Factor
import Mathlib.Tactic

/-! A dimension-free version of the stabilizer estimate in
oscillator.md (4). It controls the whole restricted character,
with any contraction inserted, in a single Haar integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction
variable {N d : ℕ+} {R : Action N d}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {U : Representation ℂ (H N) W}
variable (hR : IsType R) (hU : ∀ y, Continuous (fun g => U g y))
  (hn : ∀ g y, ‖U g y‖ = ‖y‖)

section

variable {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℂ (Carrier d))

theorem image_square (hs : Separated R U e) (A : Module.End ℂ (Carrier d))
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (w : W) :
    ‖image hR hU hn e A w‖ ^ 2 ≤ ‖image hR hU hn e 1 w‖ * ‖w‖ := by
  refine (synthesis e (fun i => intertwine hR hU hn (e i) w) hs A hA).trans ?_
  rw [square_eq hR hU hn e w]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem image_le (hs : Separated R U e) (A : Module.End ℂ (Carrier d))
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (w : W) :
    ‖image hR hU hn e A w‖ ≤ ‖w‖ := by
  have ht := image_square hR hU hn e hs 1 (fun _ => le_rfl) w
  have hu : ‖image hR hU hn e 1 w‖ ≤ ‖w‖ := by
    by_contra! hx
    have hp := (norm_nonneg w).trans_lt hx
    exact ht.not_gt (by rw [sq]; exact mul_lt_mul_of_pos_left hx hp)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  exact (image_square hR hU hn e hs A hA w).trans
    ((mul_le_mul_of_nonneg_right hu (norm_nonneg w)).trans_eq (sq _).symm)

end

include hR hU hn

theorem bound (A : Module.End ℂ (Carrier d)) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (v w : W) :
    ‖∫ g : H N, conj (LinearMap.trace ℂ _ (A * R g.val)) * ⟪v,U g w⟫_ℂ ∂haar (H N)‖ ≤
      ‖v‖ * ‖w‖ := by
  obtain ⟨ι,hι,e,hs⟩ := separated_basis hR hn
  rw [factor hR hU hn e A v w]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (image_le hR hU hn e hs A hA w) (norm_nonneg _))

theorem bound_shift (g : GroupO N) (v w : W) :
    ‖∫ u : H N, conj (LinearMap.trace ℂ _ (R (g*u.val))) * ⟪v,U u w⟫_ℂ ∂haar (H N)‖ ≤
      ‖v‖ * ‖w‖ := by
  simp_rw [map_mul R]
  exact bound hR hU hn (R g) (fun x => (hR.2.2 g x).le) v w

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
