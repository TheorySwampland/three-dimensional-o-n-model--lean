module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Affine

/-! A translation preserves the price ratio for appending the background.
Check both factors against the same test before taking either average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow
open Acceleration
open Acceleration.Support (Space displace)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X X' Y Y' : Finset Site} {z : Site}

open Acceleration.Support (Fiber slide)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (translate translate_price)
open Network.Flow.Slot (price)

namespace Append

variable (η : Wide) (hr : 0 < r) (hu : r/2 ≤ u)
    (e : Register.shift z X = X') (f : Register.shift z Y = Y')
    (g : Register.shift z (X \ Y) = X' \ Y') (hy : Y ⊆ X) (hy' : Y' ⊆ X')
    (w : Fiber F (r/2) r Y) (b : Fiber F (r/2) r (X \ Y))

theorem append_slide : append hr hu hy' (slide f w, slide g b) =
    slide e (append hr hu hy (w,b)) :=
  Subtype.ext (Support.translate_join (r • embed z) w.val b.val).symm

theorem ratio_slide : ratio (X := X') (Y := Y') η (slide f w, slide g b) =
    ratio (X := X) (Y := Y) η (w,b) := by
  let a := r • embed z
  change price F η.val (Flow.join (translate a w.val) (translate a b.val)) /
      (price F η.val (translate a w.val) * price F η.val (translate a b.val)) =
    price F η.val (Flow.join w.val b.val) / (price F η.val w.val * price F η.val b.val)
  rw [← Support.translate_join, translate_price, translate_price, translate_price]

theorem extend_slide (ν : Space F (r/2) r (X \ Y)) (μ : Space F (r/2) r Y) :
    extend η hr hu hy' (displace g ν) (displace f μ) =
      displace e (extend η hr hu hy ν μ) := by
  change move η hr hu hy' (N.product (displace f μ) (displace g ν)) =
    displace e (move η hr hu hy (N.product μ ν))
  apply N.ext
  intro t
  simp only [move, displace, N.eval_push, N.eval_reindex, N.eval_product]
  refine congrArg (N.eval _ μ) (Table.ext fun x => ?_)
  simp only [N.pre_apply, N.average_apply, N.eval_reindex]
  refine congrArg (N.eval _ ν) (Table.ext fun y => ?_)
  simp only [N.pre_apply, N.slice_apply, N.pull_apply]
  rw [append_slide hr hu e f g hy hy', ratio_slide η f g]

end Append

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
