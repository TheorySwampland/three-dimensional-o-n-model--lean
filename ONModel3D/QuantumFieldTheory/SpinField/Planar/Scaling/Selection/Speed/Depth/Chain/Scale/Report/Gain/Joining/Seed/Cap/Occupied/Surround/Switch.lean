module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Involution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Implement the shifted inversion by two real similarities and a single change between opposite poles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Reverse (Outside product)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d b : ℝ}
    {n m : ℕ} {x y : Mark.Space ℝ} {u : Fin n → Leg} {w : Network.Flow.Family}

open Reverse (reflected reflected_leg reflected_injective opposite dilation turn turn_eq)
open Atlas (north north_norm)
open Stress.Geometry (radius_pos)
open UniqueCFT.Kelvin (inv)

def shift (c : Point 2) : Sphere := (-c,⟨1,one_pos⟩)

def after (c : Point 2) (hr : 0 < r) : Sphere :=
  (c,⟨r^2/4,div_pos (pow_pos hr _) (by norm_num)⟩)

theorem shift_center (i : Leg) : (placeLeg (shift c) i).1 = i.1-c := by
  change -c + (1:ℝ) • i.1 = _
  rw [one_smul,sub_eq_neg_add]

theorem transform {i : Leg} (hr : 0 < r) (hi : i.1 ≠ c) :
    placeLeg (after c hr) (Mixed.leg (-north) north (placeLeg (shift c) i)) = opposite c r i := by
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · change c + (r^2/4) • Atlas.change (-north) north (placeLeg (shift c) i).1 = reflected c r i.1
    rw [shift_center,Reverse.switch (sub_ne_zero.mpr hi),smul_smul,reflected,turn,add_comm]
    rw [div_mul_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  change r^2/4 * ((Mixed.scale (-north) north (placeLeg (shift c) i).1).val *
    (1*i.2.1.val)) = _
  rw [shift_center,Reverse.switch_scale (sub_ne_zero.mpr hi),(reflected_leg hr hi).unit,dilation]
  ring

def invert (c : Point 2) (hr : 0 < r) :=
  (affine ℝ (after c hr)).comp ((Mixed.lift ℝ (-north) north).comp (affine ℝ (shift c)))

theorem invert_product (hr : 0 < r) (hu : ∀ i, (u i).1 ≠ c) :
    invert c hr (product u) = product (opposite c r ∘ u) := by
  rw [product,map_prod,product]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [invert,AlgHom.comp_apply,affine_token,Mixed.lift_token,transform hr (hu i),
    Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
