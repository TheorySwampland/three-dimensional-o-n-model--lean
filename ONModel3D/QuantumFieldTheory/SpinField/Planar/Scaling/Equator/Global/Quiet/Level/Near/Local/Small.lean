module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Screen.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact perturbation is measured by its relative height in
a smooth ball. Its vacuum scale includes the full volume gain under
dilation, including for a sign-changing perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Local

open Critical Critical.Interaction MeasureTheory Real Set
open Collision (Window)
open QFTInfra.Foundation (Point)
open Stress.Multiple.Expansion.Window (placeTest placeTest_image)
open Stress.Geometry (interaction_radius radius_smul)

variable {Q : FieldLaw 2} {c Δ A B s t : ℝ} {x : Point 2} {f g : RealTest}

structure Small (Δ : ℝ) (x : Point 2) (s A : ℝ) (f : RealTest) : Prop where
  compact : HasCompactSupport ⇑f
  abs : ∀ y, |f y| ≤ A * Screen.mask s x y * Sphere.weight (3-Δ) y

def patch (hs : 0 < s) (x : Point 2) : RealTest :=
  (Screen.mask_compact hs x).toSchwartzMap (Screen.mask_smooth s x)

def canopy (Δ A : ℝ) (hs : 0 < s) (x : Point 2) : RealTest :=
  ((Screen.mask_compact hs x).mul_right (f' := Sphere.weight (3-Δ))).smul_left
    (f := fun _ => A) |>.toSchwartzMap
      (contDiff_const.smul ((Screen.mask_smooth s x).mul (Sphere.smooth_weight _)))

theorem patch_window (hs : 0 < s) (x : Point 2) : Window (patch hs x) :=
  ⟨Screen.mask_compact hs x,fun _ => (Screen.mask_mem _ _ _).1⟩

theorem canopy_apply (Δ A : ℝ) (hs : 0 < s) (x y : Point 2) :
    canopy Δ A hs x y = A * Screen.mask s x y * Sphere.weight (3-Δ) y := (mul_assoc _ _ _).symm

theorem canopy_window (Δ : ℝ) (hA : 0 ≤ A) (hs : 0 < s) (x : Point 2) :
    Window (canopy Δ A hs x) := by
  refine ⟨((Screen.mask_compact hs x).mul_right (f' := Sphere.weight (3-Δ))).smul_left
    (f := fun _ => A),fun y => ?_⟩
  rw [canopy_apply]
  exact mul_nonneg (mul_nonneg hA (Screen.mask_mem _ _ _).1) (Sphere.weight_pos _ _).le

theorem patch_eq (Δ : ℝ) (hs : 0 < s) (x : Point 2) :
    patch hs x = s^(3-Δ) • placeTest Δ ⟨s,hs⟩ x (patch one_pos 0) := by
  refine SchwartzMap.ext fun y => ?_
  let z := s⁻¹ • (y-x)
  have he : s • z + x = y := by unfold z; rw [smul_inv_smul₀ hs.ne',sub_add_cancel]
  have hh : placeTest Δ ⟨s,hs⟩ x (patch one_pos 0) y = s^(Δ-3) * patch one_pos 0 z :=
    (congrArg (placeTest Δ ⟨s,hs⟩ x (patch one_pos 0)) he).symm.trans (placeTest_image _ _ _ _ _)
  rw [smul_apply,smul_eq_mul,hh,← mul_assoc,← rpow_add hs,
    show 3-Δ+(Δ-3) = 0 by ring,rpow_zero,one_mul]
  change Screen.mask s x y = Screen.mask 1 0 z
  unfold z
  rw [Screen.mask,Screen.mask,sub_zero,one_pow,div_one]
  simp only [interaction_radius,radius_smul (inv_pos.mpr hs).le,mul_pow,inv_pow,div_eq_inv_mul]

theorem Small.scale (h : Small Δ x s A f) (t : ℝ) : Small Δ x s (|t| * A) (t • f) := by
  refine ⟨h.compact.smul_left (f := fun _ => t),fun y => ?_⟩
  rw [smul_apply,smul_eq_mul,abs_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.abs y) (abs_nonneg t)

theorem Small.bound (h : Small Δ x s A f) (hA : 0 ≤ A) (y : Point 2) :
    |f y| ≤ A * Sphere.weight (3-Δ) y :=
  (h.abs y).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hA (Screen.mask_mem _ _ _).2) (Sphere.weight_pos _ _).le)

variable (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)

def size (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (A s : ℝ) :=
  2*A * s^(3-Δ) * ‖reading hu (patch one_pos 0)‖

include hc in
theorem patch_norm (hs : 0 < s) (x : Point 2) :
    ‖reading hu (patch hs x)‖ = s^(3-Δ) * ‖reading hu (patch one_pos 0)‖ := by
  rw [patch_eq Δ hs x,show reading hu (s^(3-Δ) • placeTest Δ ⟨s,hs⟩ x (patch one_pos 0)) =
    s^(3-Δ) • reading hu (placeTest Δ ⟨s,hs⟩ x (patch one_pos 0))
    from map_smul (Stack.readLinear hu) _ _,norm_smul,Real.norm_of_nonneg
    (rpow_pos_of_pos hs _).le,Screen.price hu hc hs x (patch_window _ _)]

include hc in
theorem price (hd : Δ ≤ 3) (hA : 0 ≤ A) (hs : 0 < s) (hf : Window f)
    (hb : ∀ y, f y ≤ 2*canopy Δ A hs x y) :
    ‖reading hu f‖ ≤ size hu A s := by
  have h : ∀ y, f y ≤ ((2*A) • patch hs x) y := by
    intro y
    rw [smul_apply,smul_eq_mul,mul_assoc]
    refine (hb y).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [canopy_apply]
    exact mul_le_of_le_one_right (mul_nonneg hA (Screen.mask_mem _ _ _).1)
      (Sphere.weight_le (sub_nonneg.mpr hd) _)
  refine (Screen.price_mono hu hf h).trans_eq ?_
  rw [show reading hu ((2*A) • patch hs x) = (2*A) • reading hu (patch hs x)
    from map_smul (Stack.readLinear hu) _ _,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*A),
    patch_norm hu hc hs x,size]
  ring

include hc in
theorem decompose (hd : Δ ≤ 3) (hA : 0 ≤ A) (hs : 0 < s) (h : Small Δ x s A f) :
    ∃ a b : RealTest, Window a ∧ Window b ∧ f = a-b ∧
      (∀ y, b y ≤ A * Sphere.weight (3-Δ) y) ∧
      ‖reading hu a‖ ≤ size hu A s ∧ ‖reading hu b‖ ≤ size hu A s := by
  let b := canopy Δ A hs x
  have hb := canopy_window Δ hA hs x
  have he (y) : |f y| ≤ b y := by rw [show b y = _ from canopy_apply _ _ _ _ _]; exact h.abs y
  have ha : Window (f+b) := ⟨h.compact.add hb.1,fun y => by
    rw [add_apply]
    linarith only [(abs_le.mp (he y)).1]⟩
  refine ⟨f+b,b,ha,hb,(add_sub_cancel_right _ _).symm,fun y => ?_,
    price hu hc hd hA hs ha (x := x) (fun y => ?_),price hu hc hd hA hs hb (x := x) (fun y => ?_)⟩
  · unfold b
    rw [canopy_apply]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA (Screen.mask_mem _ _ _).2)
      (Sphere.weight_pos _ _).le
  · change f _ + b y ≤ 2*b y
    linarith only [(abs_le.mp (he y)).2]
  exact le_mul_of_one_le_left (hb.2 y) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Local
end
