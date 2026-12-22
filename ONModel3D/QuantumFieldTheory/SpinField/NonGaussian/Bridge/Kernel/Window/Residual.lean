module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Disclosure
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Trail

/-! The vacuum norm, the two endpoint projections, and the one-visit
mass off a site use the same exposed bonds and the same orientation shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

open StatisticalMechanics.PhaseDiagram XY Bridge.Orientation Switch

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Graph I E} {J : E → ℝ}
local notation "B" => List (I × I)

theorem mass_piece (hJ : ∀ e, 0 ≤ J e) (y : I) (A D : Charge I) (ends : List I)
    {F : B → ℝ} {s : ℝ} (hm : Mass g J (fun l => F l * orient l (A*D)) s)
    (hf : ∀ l, F l = Loop.split l (fun d r =>
      Loop.disc y d * Loop.factor y d r ends * orient r (A/D))) :
    Mass g J (piece g J y A D ends) s := by
  refine Mass.regroup ?_ hJ ?_ (piece_series g J hJ y A D ends)
  · refine hm.congr fun l => ?_
    rw [hf,split_orient]
  · intro d r
    exact mul_nonneg (mul_nonneg (mul_nonneg (Loop.disc_nonneg y d)
      (Loop.factor_nonneg y d r ends)) (orient_nonneg _ _)) (orient_nonneg _ _)

theorem mass_diag (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (y : I) (A : Charge I) :
    Mass g J (piece g J y A A []) (fourier g.charge J A ^ 2) := by
  refine mass_piece hJ y A A [] (F := fun l => orient l 1) ?_ ?_
  · simpa only [mul_inv_cancel,div_inv_eq_mul,Current.fourier_inv,sq] using
      Mass.fourier_product g hJ A A⁻¹
  · intro l
    rw [div_self']
    exact Loop.orient_split y l

local macro "balance_charge" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
             abel))

theorem mass_miss (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (y : I) (P : Charge I)
    (hp : 0 < fourier g.charge J P) (i j : I) :
    Mass g J (piece g J y (P * evaluation i / evaluation j) P [i,j])
      ((Switch.background g J P i j -
        Switch.background g J P i y * Switch.background g J P y j) * fourier g.charge J P ^ 2) := by
  have h := (Mass.background_total g hJ P hp i j).sub (Mass.background_hit g hJ P hp i j y)
  simp only [← sub_mul,div_inv_eq_mul] at h
  apply mass_piece hJ y _ _ _ h
  intro l
  rw [show P * evaluation i / evaluation j / P = evaluation i / evaluation j by balance_charge]
  exact Loop.miss y l i j

theorem mass_visit_miss (hJ : ∀ e, 0 ≤ J e) {P : Charge I}
    (hp : 0 < fourier g.charge J P) {i j : I} (x y : I) {b : ℝ}
    (hb : Reading g J P i j (fun w => hit x w * hit y w) b) :
    Mass g J (piece g J y (P * evaluation i / evaluation x)
      (P * evaluation x / evaluation j) [i,j])
      ((Switch.background g J P i x * Switch.background g J P x j - b) *
        fourier g.charge J P ^ 2) := by
  have h := (Mass.background_hit g hJ P hp i j x).sub hb
  have hδ : P * evaluation i / evaluation j / P⁻¹ =
      (P * evaluation i / evaluation x) * (P * evaluation x / evaluation j) := by
    balance_charge
  simp only [← sub_mul,hδ] at h
  apply mass_piece hJ y _ _ _ h
  intro l
  rw [show (P * evaluation i / evaluation x) / (P * evaluation x / evaluation j) =
    evaluation i * evaluation j / evaluation x ^ 2 by balance_charge]
  exact Loop.visit_miss y l i j x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
