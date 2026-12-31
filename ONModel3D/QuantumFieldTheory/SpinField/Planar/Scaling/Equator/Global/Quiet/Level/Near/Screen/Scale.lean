module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Density.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Density.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Put a microscopic ball in unit coordinates. The joint law
preserves the expectation and the vacuum price, even for a probe
much smaller than the ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Screen

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open Collision (Window)
open QFTInfra.Foundation (Point)
open Stress.Multiple.Expansion.Window (placeTest placeTest_compact placeTest_image)
open Ward (atField)
open Sphere.Probe (joint_integral)
open Stress.Geometry (interaction_radius radius_smul)

variable {Q : FieldLaw 2} {c Δ m ε s : ℝ} {x : Point 2}
    {f g : RealTest} (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)

def zoom (Δ : ℝ) (hm : 0 < m) (x : Point 2) :=
  placeTest Δ ⟨m,hm⟩ (-(m • x))

theorem zoom_apply (Δ : ℝ) (hm : 0 < m) (x : Point 2) (f : RealTest) (y : Point 2) :
    zoom Δ hm x f y = m^(Δ-3)*f (x + m⁻¹ • y) := by
  have he : m • (x + m⁻¹ • y) + -(m • x) = y := by
    rw [smul_add,smul_inv_smul₀ hm.ne']
    abel
  exact (congrArg (zoom Δ hm x f) he).symm.trans (placeTest_image Δ ⟨m,hm⟩ _ _ _)

theorem zoom_window (Δ : ℝ) (hm : 0 < m) (x : Point 2) (hf : Window f) :
    Window (zoom Δ hm x f) := by
  refine ⟨placeTest_compact _ _ _ hf.1,fun y => ?_⟩
  rw [zoom_apply]
  exact mul_nonneg (rpow_pos_of_pos hm _).le (hf.2 _)

include hc in
theorem place_pair (hm : 0 < m) (x : Point 2) (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) :
    Sphere.Probe.joint (reading hu f) (reading hu g) =
      Sphere.Probe.joint (reading hu (placeTest Δ ⟨m,hm⟩ x f))
        (reading hu (placeTest Δ ⟨m,hm⟩ x g)) := by
  refine Density.similarity hu hc (M := 1) (by simp) hm x hf hg (fun y => ?_) (fun y => ?_)
  · rw [Matrix.one_mulVec,placeTest_image]
  rw [Matrix.one_mulVec,placeTest_image]

include hc in
theorem zoom_mean (hm : 0 < m) (x : Point 2) (hf : Window f) (hg : Window g) :
    atField (reading hu (zoom Δ hm x f)) (reading hu (zoom Δ hm x g)) =
      atField (reading hu f) (reading hu g) :=
  (Density.joint_mean (place_pair hu hc hm _ hf.1 hg.1)).symm

include hc in
theorem price (hm : 0 < m) (x : Point 2) (hf : Window f) :
    ‖reading hu (placeTest Δ ⟨m,hm⟩ x f)‖ = ‖reading hu f‖ := by
  let X := reading hu f
  let Y := reading hu (placeTest Δ ⟨m,hm⟩ x f)
  have he := place_pair hu hc hm x hf.1 hf.1
  have hs := congrArg (fun μ : Measure (ℝ × ℝ) => ∫ z, z.1 ^ 2 ∂μ) he
  have hi := (joint_integral X X (F := fun z => z.1^2) (by fun_prop)).symm.trans
    (hs.trans (joint_integral Y Y (F := fun z => z.1^2) (by fun_prop)))
  exact (sq_eq_sq₀ (norm_nonneg Y) (norm_nonneg X)).mp
    ((norm_sq_eq Y).trans (hi.symm.trans (norm_sq_eq X).symm))

theorem sample_eq (Δ : ℝ) (hε : 0 < ε) (x : Point 2) :
    Mean.sample hε x = ε^(-Δ) • placeTest Δ ⟨ε,hε⟩ x (Mean.sample one_pos 0) := by
  refine SchwartzMap.ext fun y => ?_
  let z := ε⁻¹ • (y-x)
  have he : ε • z + x = y := by rw [show z = ε⁻¹ • (y-x) from rfl,smul_inv_smul₀ hε.ne',sub_add_cancel]
  have hh : placeTest Δ ⟨ε,hε⟩ x (Mean.sample one_pos 0) y = ε^(Δ-3) * Mean.sample one_pos 0 z :=
    (congrArg (placeTest Δ ⟨ε,hε⟩ x (Mean.sample one_pos 0)) he).symm.trans (placeTest_image _ _ _ _ _)
  rw [smul_apply,smul_eq_mul,hh,← mul_assoc,← rpow_add hε,show -Δ+(Δ-3) = -3 by ring,
    rpow_neg hε.le,show ε^(3:ℝ) = ε^3 from rpow_natCast _ 3,Mean.sample_apply,Mean.sample_apply,
    Mean.kernel,Mean.kernel,one_pow,inv_one,one_mul,sub_zero,one_smul]

include hc in
theorem sample_price (hε : 0 < ε) (x : Point 2) :
    ‖reading hu (Mean.sample hε x)‖ = ε^(-Δ) * ‖reading hu (Mean.sample one_pos 0)‖ := by
  rw [sample_eq Δ hε x,show reading hu (ε^(-Δ) • placeTest Δ ⟨ε,hε⟩ x (Mean.sample one_pos 0)) =
    ε^(-Δ) • reading hu (placeTest Δ ⟨ε,hε⟩ x (Mean.sample one_pos 0))
    from map_smul (Stack.readLinear hu) _ _,norm_smul,Real.norm_of_nonneg
    (rpow_pos_of_pos hε _).le,price hu hc hε x (Mean.sample_window _ _)]

theorem sample_support (Δ : ℝ) (hm : 0 < m) (hε : 0 < ε) (hb : m*ε ≤ 2) (x y : Point 2)
    (hy : 2 < ‖y‖) : zoom Δ hm x (Mean.sample hε x) y = 0 := by
  rw [zoom_apply,Mean.sample_apply,add_sub_cancel_left]
  refine mul_eq_zero_of_right _ (by_contra fun h => ?_)
  have hh := Mean.kernel_size hε h
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hm).le,inv_mul_le_iff₀ hm] at hh
  exact hy.not_ge (hh.trans hb)

theorem local_radius (hm : 0 < m) (x : Point 2) {y : Point 2} (hy : radius y ≤ m*s) :
    radius (x + m⁻¹ • y - x) ≤ s := by
  rw [add_sub_cancel_left,interaction_radius,radius_smul (inv_pos.mpr hm).le,inv_mul_le_iff₀ hm]
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Screen
end
