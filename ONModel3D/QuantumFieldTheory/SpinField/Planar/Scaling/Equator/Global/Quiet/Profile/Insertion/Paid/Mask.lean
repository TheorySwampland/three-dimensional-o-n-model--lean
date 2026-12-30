module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Remove
import Mathlib.Tactic.Ring

/-! The reciprocal of a removed source is kept inside the observable.
It changes a reading on the punctured graph into its representative
in the full field on any enclosing volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set MeasureTheory StatisticalMechanics Stress.Fixed
open Gap.Screen.Positive.Exterior (moved_box)
open QFTInfra.Foundation (Point)
open Price (Paid Hole)

variable {F : Frame} {B u v d M : ℝ} {f g : Point 2 → ℝ}
    {I : Finset Site} {X : Observable} {z : Site}

def region (F : Frame) (z : Site) (d : ℝ) := move z (box ⌈8*d*exp F.t⌉₊)

def mask (F : Frame) (u : ℝ) (z : Site) (f : Point 2 → ℝ) (X : Observable) :=
  X * F.weight (-F.removed u z f)

theorem region_mono (F : Frame) (z : Site) (hu : u ≤ v) : F.region z u ⊆ F.region z v :=
  moved_box z (Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num)) (exp_pos _).le))

theorem site_neg (F : Frame) (g : Point 2 → ℝ) : F.site (-g) = -F.site g := by
  funext z
  simp only [site,Pi.neg_apply,neg_mul,integral_neg,neg_div]

theorem mask_restore (hρ : 0 < F.ρ) (hf : PositiveSource f B)
    (h : F.CoversField (F.removed u z f) I)
    (hp : Paid I (F.site (F.blank u z f)) X M) :
    Paid I (F.site f) (F.mask u z f X) M := by
  have hg := hf.removed F u z
  have hk : F.CoversField (-F.removed u z f) I :=
    fun x hx => h x (by simpa only [Pi.neg_apply,neg_ne_zero] using hx)
  have he := hp.restore (site_nonneg hρ (hf.blank F u z).nonneg)
    (site_nonneg hρ hg.nonneg) (h.site_support hρ)
  rw [blank,site_sub hρ hf.integrable hg.integrable,sub_add_cancel] at he
  rw [mask,hk.weight_eq hρ hg.integrable.neg,site_neg]
  exact he

theorem mask_sub (F : Frame) (u : ℝ) (z : Site) (f : Point 2 → ℝ) (X Y : Observable) :
    F.mask u z f (X-Y) = F.mask u z f X - F.mask u z f Y := sub_mul ..

theorem mask_smul (F : Frame) (u : ℝ) (z : Site) (f : Point 2 → ℝ) (a : ℝ) (X : Observable) :
    F.mask u z f (a • X) = a • F.mask u z f X := smul_mul_assoc ..

theorem mask_difference (hρ : 0 < F.ρ) (hf : PositiveSource f B)
    (u v : ℝ) (z : Site) (X : Observable) :
    F.mask u z f X - F.mask v z f X =
      F.mask v z f (X * (F.weight (F.band u v z f)-1)) := by
  have he : F.field (F.band u v z f) =
      F.field (F.removed v z f) - F.field (F.removed u z f) := by
    rw [band,blank,blank,sub_sub_sub_cancel_left,
      field_sub hρ (hf.removed F v z).integrable (hf.removed F u z).integrable]
  have hn (g : Point 2 → ℝ) (σ) : F.field (-g) σ = -F.field g σ := by
    simp only [field,Pi.neg_apply,neg_mul,integral_neg]
  funext σ
  simp only [mask,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,weight,hn,he]
  have hh : exp (F.field (F.removed v z f) σ - F.field (F.removed u z f) σ) *
      exp (-F.field (F.removed v z f) σ) = exp (-F.field (F.removed u z f) σ) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← hh]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
