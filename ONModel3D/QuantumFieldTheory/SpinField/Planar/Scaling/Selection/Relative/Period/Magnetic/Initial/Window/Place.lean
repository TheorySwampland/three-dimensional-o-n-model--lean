module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Place
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Evaluate one compact polynomial measure in any affine cell.
The local aperture factors cancel, and the remaining scale is the
primary Jacobian for the physically placed tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window

open MeasureTheory Network Network.Flow Critical Finset
open Slot (Mass Local point)
open Mobius.Table (monic)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_image)
open Stress.Shear.Net.Window (mass)
open QFTInfra.Foundation (Config Point)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {n : ℕ}

def block (p : Polynomial q) : Block := ⟨p.n,p.color,fun i => p.test (p.color i)⟩

theorem compact (p : Polynomial q) : (block p).compact :=
  fun _ => (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (p.support _)

def image (r : Spacing) (z : Point 2) (x : Config 2 n) : Config 2 n :=
  r.val • x + fun _ => z

theorem change_scale (G : Config 2 n → ℝ) (r : Spacing) (z : Point 2) :
    (∫ y, G y) = r.val^(3*n) * ∫ x, G (image r z x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hd : Module.finrank ℝ (Config 2 n) = 3*n := by
    change Module.finrank ℝ (Fin n → Point 2) = 3*n
    rw [Module.finrank_pi_fintype]
    simp [Point,Nat.mul_comm]
  let A := fun x => G (x + fun _ => z)
  change _ = _ * ∫ x, A (r.val • x)
  rw [Measure.integral_comp_smul_of_nonneg volume A r.val (hR := r.property.le),
    hd,smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero _ r.property.ne')]
  exact (integral_add_right_eq_self G (fun _ => z)).symm

theorem integrate_place (b : Block) (d : ℝ) (r : Spacing) (z : Point 2)
    (H : Mobius.Table → ℝ) :
    integrate (b.place d r z) H =
      ∫ x, ((r.val^d)^b.n * H (monic b.l (image r z x))) * mass b.f x := by
  rw [integrate,change_scale _ r z,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he : mass (b.place d r z).f (image r z x) = (r.val^(d-3))^b.n * mass b.f x := by
    change (∏ i, placeTest d r z (b.f i) (r.val • x i + z)) = _
    simp only [placeTest_image,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mass]
  have hr : r.val^(3*b.n) * (r.val^(d-3))^b.n = (r.val^d)^b.n := by
    rw [pow_mul,← mul_pow,Real.rpow_sub r.property,Real.rpow_ofNat,
      mul_div_cancel₀ _ (pow_ne_zero _ r.property.ne')]
  dsimp only [density]
  rw [he]
  change r.val^(3*b.n) * (H (monic b.l (image r z x)) * _) = _
  rw [← hr]
  ring

theorem evaluate (p : Polynomial q) (hw : Admissible F η d)
    {f : Mass F u → ℝ} (hf : Tested f) (K : Config 2 p.n → ℝ)
    (he : ∀ x, Good q x → f (point η (g.diagram p.color x)) =
      (∏ i, (g.unitAt x i).val^d) * K x) :
    f (p.mass g hw) = ∫ x, K x * mass (block p).f x := by
  obtain ⟨L,hL⟩ := hf
  let J : Critical.Interaction.Kernel 2 := fun k c x =>
    (∏ i, (g.unitAt x i).val^d)⁻¹ * f (point η (g.diagram c x))
  have hj : Reads g η d L J := by
    intro k c x _
    have hp := prod_pos (s := univ) (fun i _ => Real.rpow_pos_of_pos (g.unitAt x i).property d)
    dsimp only [J]
    rw [mul_inv_cancel_left₀ hp.ne',hL]
  refine (hL _).trans ((p.eval g hw L).trans ((hj.integral p.color p.support).trans ?_))
  refine integral_congr_ae ?_
  filter_upwards [ae_injective_config p.n] with x hx
  by_cases hn : (∏ i, p.test (p.color i) (x i)) = 0
  · change _ * _ = _ * ∏ i, p.test (p.color i) (x i)
    rw [hn,mul_zero,mul_zero]
  have hu : Good q x := good x hx (fun i => mem_closedBall_zero_iff.mp
    (p.support _ (subset_tsupport _ (prod_ne_zero_iff.mp hn i (mem_univ _)))))
  have hp := prod_pos (s := univ) (fun i _ => Real.rpow_pos_of_pos (g.unitAt x i).property d)
  dsimp only [J]
  rw [he x hu,inv_mul_cancel_left₀ hp.ne']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window
end
