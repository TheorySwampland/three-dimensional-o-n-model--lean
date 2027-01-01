module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translate the weighted spin law and the insertion together, retaining the off-grid displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open Source.Lattice (Units scalePrice stretch lengthCost sourcePrice fieldCost chartDecay)
open Equator.Quiet.Profile.Insertion (cut cut_mem Edge)
variable {c y p₀ : Point 2} {σ m : ℝ}

open Stress.Fixed.Construction.Displacement (shift_mean)
open QFTInfra.LatticeMaximalCorrelation (shift_zero shift_shift)

theorem translate_field (h : ∀ x, g (x+F.position z) = f x) :
    F.field g = shift z (F.field f) := by
  funext ξ
  change (∫ x, g x * F.point x ξ) = ∫ x, f x * shift z (F.point x) ξ
  rw [← integral_add_right_eq_self _ (F.position z)]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [h,Frame.point_shift])

theorem translate_mean (hν : IsFreeBoundaryState betaChi F.ν)
    (h : ∀ x, g (x+F.position z) = f x) (hf : IsBoundedObservable (F.weight f))
    (hx : IsBoundedObservable X) :
    F.mean g (shift z X) = F.mean f X := by
  have hw : F.weight g = shift z (F.weight f) := by
    unfold Frame.weight
    rw [translate_field h]
    rfl
  rw [Frame.mean,Frame.mean,hw,Gap.Pressure.tilted,Gap.Pressure.tilted]
  exact congrArg₂ (· / ·) (shift_mean hν (hx.mul hf).1 z) (shift_mean hν hf.1 z)

theorem translate_cov (hν : IsFreeBoundaryState betaChi F.ν)
    (h : ∀ x, g (x+F.position z) = f x) (hf : IsBoundedObservable (F.weight f))
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) :
    cov F g (shift z X) (shift z Y) = cov F f X Y := by
  rw [cov,cov,translate_mean hν h hf hx,translate_mean hν h hf hy]
  exact congrArg (· - _) (translate_mean hν h hf (hx.mul hy))

theorem translate_insert {ω' : Point 2 → ℝ}
    (h : ∀ x, g (x+F.position z) = f x) (hw : ω' (F.position z) = ω 0) :
    F.insert u z g ω' = shift z (F.insert u 0 f ω) := by
  have hg := h 0
  rw [zero_add] at hg
  have he : ∀ x, F.removed u z g (x+F.position z) = F.removed u 0 f x := by
    intro x
    rw [Frame.removed,Frame.removed,h,Frame.position_zero,add_sub_cancel_right,sub_zero]
  have hp : F.point (F.position z) = shift z (F.point 0) := by
    simpa only [zero_add] using F.point_shift 0 z
  rw [Frame.insert,Frame.insert,Frame.correction,Frame.correction,Frame.position_zero,
    translate_field he,hw,hg,shift_zero,hp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
