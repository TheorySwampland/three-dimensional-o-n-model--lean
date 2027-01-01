module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Guards
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing both disjoint apertures leaves a positive field which vanishes in a neighborhood of either site. The product of the two masks is its unnormalized reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}

def empty (F : Frame) (z : Site) (u : ℝ) (f : Point 2 → ℝ) :=
  F.blank u z (F.blank u 0 f)

theorem empty_source (hf : PositiveSource f B) (F : Frame) (z : Site) (u : ℝ) :
    PositiveSource (empty F z u f) B := (hf.blank F u 0).blank F u z

theorem empty_left (hf : PositiveSource f B) (F : Frame) (z : Site) (u : ℝ) :
    empty F z u f ≤ F.blank u 0 f := Frame.blank_le (hf.blank F u 0).nonneg F u z

theorem empty_right (hf : PositiveSource f B) (F : Frame) (z : Site) (u : ℝ) :
    empty F z u f ≤ F.blank u z f := by
  have he : empty F z u f = F.blank u 0 (F.blank u z f) := by
    funext y
    simp only [empty,Frame.blank,Pi.sub_apply,Frame.removed]
    ring
  rw [he]
  exact Frame.blank_le (hf.blank F u z).nonneg F u 0

theorem empty_le (hf : PositiveSource f B) (F : Frame) (z : Site) (u : ℝ) :
    empty F z u f ≤ f := (empty_left hf F z u).trans (Frame.blank_le hf.nonneg F u 0)

theorem empty_eq (hu : 0 < u) (hz : 8*u ≤ ‖F.position z‖) :
    empty F z u f = f - F.removed u 0 f - F.removed u z f := by
  have hh : F.removed u z (F.blank u 0 f) = F.removed u z f := by
    funext y
    by_cases he : 4*u ≤ ‖y - F.position z‖
    · simp only [Frame.removed,Insertion.cut_zero hu he,mul_zero]
    have ht := norm_le_norm_sub_add (F.position z) y
    rw [norm_sub_rev] at ht
    have hy : 4*u ≤ ‖y‖ := by linarith only [he,ht,hz]
    simp only [Frame.removed,Frame.blank,Pi.sub_apply,Frame.position_zero,sub_zero,
      Insertion.cut_zero hu hy,mul_zero,sub_zero]
  exact congrArg (F.blank u 0 f - ·) hh

theorem raw_empty (hρ : 0 < F.ρ) (hf : CompactSource f) (hu : 0 < u)
    (hz : 8*u ≤ ‖F.position z‖) :
    Source.Expansion.raw F f (F.mask u 0 f X * F.mask u z f Y) = Source.Expansion.raw F (empty F z u f) (X*Y) := by
  have hn (g : Point 2 → ℝ) (σ) : F.field (-g) σ = -F.field g σ := by
    simp only [Frame.field,Pi.neg_apply,neg_mul,integral_neg]
  have h₁ := hf.removed F u 0
  have h₂ := hf.removed F u z
  have he (σ) : F.weight (empty F z u f) σ = F.weight (-F.removed u 0 f) σ *
      F.weight (-F.removed u z f) σ * F.weight f σ := by
    simp only [Frame.weight,hn,empty_eq hu hz,Frame.field_sub hρ
      (hf.integrable.sub h₁.integrable) h₂.integrable,Frame.field_sub hρ hf.integrable h₁.integrable,
      Pi.sub_apply,← exp_add]
    congr 1
    ring
  unfold Source.Expansion.raw
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Frame.mask,Pi.mul_apply,he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
