module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Heights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm.Rigid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The translation and dilation used to read an enclosing disk also identify every open patch in its affine chart. This is needed for the common survey on the scaled annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Filter Set Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Geometry.Pulse (plane develop isOpen_develop develop_image_preimage)
open UniqueCFT.Geometry.Wedge (Translation Motion conjugate conjugate_mul conjugate_inv)
open UniqueCFT.Modular.Table (translation translate_eq)
open Rigid.Special.Axis.MagneticNet.Disk (shift_develop_image)
open Rigid.Special.Axis.Dilation (Space Speed Dilates dilation)
open Thermal.Dose.Transport.Physical (scaling)
open Real (log exp)
open scoped Topology Pointwise
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {V : ℝ → Motion H} {T : Translation H} {w : ℂ}
    {s α p D r u : ℝ} {U : Motion H}
    (f : Space G T V) (β : Speed G T) (h : Dilates G T (dilation β.future))
local notation "M" => planeNet G.net


def chart (β : Speed G T) (w : ℂ) (D : ℝ) :=
  translation T (plane w) * scaling β (log D)

def forward (β : Speed G T) (V : Motion H) (p : ℝ) :=
  (V * scaling β (log p⁻¹))⁻¹

include h in
theorem dilates (hs : 0 < s) (A : Set ℂ) (ho : IsOpen A) :
    conjugate (scaling β (log s)) (M A) = M ((fun z : ℂ => s • z) '' A) := by
  let e : ℂ → ℂ := fun z => s • z
  have hi : Function.Injective e := fun a b he => by
    have hh := congrArg (fun x : ℂ => s⁻¹ • x) he
    simpa only [e,inv_smul_smul₀ hs.ne'] using hh
  have he := develop_image_preimage hs.ne' (e '' A)
  rw [preimage_image_eq A hi] at he
  have hm : IsOpen (e '' A) := isOpenMap_smul₀ hs.ne' A ho
  rw [planeNet_open _ ho,planeNet_open _ hm,← he]
  have hu := h.image (log s) _ (isOpen_develop ho)
  rw [Real.exp_log hs] at hu
  exact hu

include f h in
theorem carries (w : ℂ) (hD : 0 < D) (A : Set ℂ) (ho : IsOpen A) :
    conjugate (chart β w D) (M A) =
      M ((fun z : ℂ => D • z + w) '' A) := by
  have h₁ : IsOpen ((fun z : ℂ => D • z) '' A) := isOpenMap_smul₀ hD.ne' A ho
  have h₂ : IsOpen ((fun z : ℂ => D • z + w) '' A) :=
    ((Homeomorph.smulOfNeZero D hD.ne').trans (Homeomorph.addRight w)).isOpenMap A ho
  rw [chart,conjugate_mul,dilates β h hD A ho,planeNet_open _ h₁,
    translate_eq f.covariant,shift_develop_image,planeNet_open _ h₂,image_image]

include f h in
theorem affine (hs : 0 < s) (hD : 0 < D) (hα : 0 < α)
    (A : Set ℂ) (ho : IsOpen A) :
    conjugate (forward β (chart β (s • w) (s*D)) (α*D)) (placed M s A) =
      placed M 1 ((fun z => α • (z-w)) '' A) := by
  let B := (fun z => α • (z-w)) '' A
  have hB : IsOpen B :=
    ((Homeomorph.subRight w).trans (Homeomorph.smulOfNeZero α hα.ne')).isOpenMap A ho
  have hh : (fun z => (s/α) • z + s • w) '' B = s • A := by
    unfold B
    rw [image_image]
    change _ = (fun z => s • z) '' A
    exact congrArg (fun f : ℂ → ℂ => f '' A) (funext fun z => by
      rw [smul_smul,div_mul_cancel₀ _ hα.ne',smul_sub,sub_add_cancel])
  have he : chart β (s • w) (s*D) * scaling β (log (α*D)⁻¹) =
      chart β (s • w) (s/α) := by
    rw [chart,chart,mul_assoc,← (scaling β).add,← Real.log_mul
      (mul_pos hs hD).ne' (inv_pos.mpr (mul_pos hα hD)).ne',
      show s*D*(α*D)⁻¹=s/α by field_simp]
  have ht := carries f β h (s • w) (div_pos hs hα) B hB
  rw [hh] at ht
  rw [placed_one,forward,he]
  change conjugate (chart β (s • w) (s/α))⁻¹ (M (s • A)) = M B
  rw [← ht,conjugate_inv]

theorem forward_cancel (hp : 0 < p) (hr : 0 < r) :
    forward β U p * (U * scaling β (log r⁻¹)) = scaling β (log (p/r)) := by
  rw [forward,mul_inv_rev, mul_assoc,inv_mul_cancel_left,← (scaling β).neg,
    Real.log_inv,neg_neg,← (scaling β).add,
    ← Real.log_mul hp.ne' (inv_pos.mpr hr).ne',div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
