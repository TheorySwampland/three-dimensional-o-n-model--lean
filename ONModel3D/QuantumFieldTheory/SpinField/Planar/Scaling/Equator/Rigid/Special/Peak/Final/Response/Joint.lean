module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Hole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The same series estimate works for two physical marks, even
with different hole sizes and unmasked points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed
open Expansion (sensorPrice Family Posted Leg Mark)
open Price (Exponential Packing Hole bundle envelope mean)
open Source.Insertion (point_bounded)
open Equator.Quiet.Profile.Insertion (expense)


variable {X Y : Family} {j : Site}
open Expansion (measured compact)

theorem single_series (h : Patch F P f g M) (hx : Posted F P d j X N) :
    Series (N*turn P M + N*turn P M)
      (fun t => Expansion.raw F (affine f g t) (X (affine f g t))) := by
  obtain ⟨r,ha,hr,hm⟩ := hx
  cases hm with
  | cut q hq => exact cut_single h hr hq
  | sensor => exact (probe hr _).direct h

theorem joint_series (h : Patch F P f g M) (hx : Posted F P d j X N)
    (hy : Posted F P d z Y C)
    (hd : 20*d ≤ dist (F.position j) (F.position z)) :
    Series (N*C*turn P M + N*C*turn P M) (fun t => Expansion.raw F (affine f g t)
      (X (affine f g t) * Y (affine f g t))) := by
  obtain ⟨r,ha,hr,hm⟩ := hx
  obtain ⟨s,hb,hs,hn⟩ := hy
  have hh : 10*(r+s) ≤ dist (F.position j) (F.position z) := by linarith
  cases hm with
  | cut q hq =>
    cases hn with
    | cut b hq' => exact cut_joint h hr hs hq hq' hh
    | sensor => exact mixed_series h hr hs hq hh
  | sensor =>
    cases hn with
    | cut b hq =>
      rw [add_comm r s,dist_comm] at hh
      rw [mul_comm (sensorPrice ..)]
      exact (mixed_series h hs hr hq hh).congr fun _ _ =>
        congrArg (Expansion.raw F _) (mul_comm ..)
    | sensor => exact (pair_probe hr _ _).direct h

theorem measured_series (h : Patch F P f g M) (hx : Posted F P d j X N)
    (hy : Posted F P d z Y C)
    (hd : 20*d ≤ dist (F.position j) (F.position z)) :
    Series (8*N*C*(turn P M)^2)
      (fun t => Expansion.measured F (affine f g (t/2)) X Y) := by
  have he := ((joint_series h hx hy hd).product h.mass).sub
    ((single_series h hx).product (single_series h hy))
  refine (he.mono (le_of_eq (by ring))).congr fun t _ => ?_
  let b := affine f g (t/2)
  have hm : 0 < F.mass b := Source.Insertion.mass_pos (Frame.covered_weight h.smooth
    (compact h.base.toCompactSource h.direction.toCompactSource (t/2)))
  change Expansion.raw F b (X b * Y b) * F.mass b - Expansion.raw F b (X b) * Expansion.raw F b (Y b) =
    (Expansion.raw F b (X b * Y b) / F.mass b - Expansion.raw F b (X b) / F.mass b *
      (Expansion.raw F b (Y b) / F.mass b)) * F.mass b ^ 2
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
