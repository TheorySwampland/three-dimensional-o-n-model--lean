module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two marks of different types or radii have multiplicative
series prices before normalizing. The product of two first
moments and the joint term are then compared at half radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource Pricing)
open Equator.Quiet.Profile.Price (Hole)
open Source.Insertion (point_bounded cov)

variable {F : Frame} {f g : Point 2 → ℝ} {B M N C r s : ℝ} {P : Pricing F.ν B}
    {Y Z : Family} {p z : Site}

theorem Mark.joint (hy : Mark F P r p Y N) (hz : Mark F P s z Z C)
    (hr : F.Ready P r) (hs : F.Ready P s) (h : Segment F f g B M)
    (hd : 10*(r+s) ≤ dist (F.position p) (F.position z)) :
    Series (N*C*M + N*C*M) (fun t => raw F (affine f g t) (Y (affine f g t) * Z (affine f g t))) := by
  cases hy with
  | cut q hq =>
    cases hz with
    | cut b hb =>
      have h₁ := hs.large.trans
        (mul_le_mul_of_nonneg_right (hs.radius.trans hs.room) (exp_pos _).le)
      have he := (apart hq h.smooth hd h₁ hr.positive).symm.mono_right (hb.inside h.smooth)
      have hg := (h.blank r q.x).blank s b.x
      have ht := double_test hg P.wall ((avoids hq hr.positive _ _).blank _ _)
        (avoids hb hs.positive _ _) he
      refine (ht.series h.smooth hg.base hg.direction
        ((q.bounded.translate q.x).mul (b.bounded.translate b.x))).congr fun t _ => ?_
      rw [affine_blank,affine_blank,remove_two h.smooth (compact h.base h.direction t)
        hr.positive hs.positive (by linarith only [hr.positive,hs.positive,hd])]
    | sensor => exact mixed h hr hs hq hd
  | sensor =>
    cases hz with
    | cut b hb =>
      rw [add_comm r s,dist_comm] at hd
      rw [mul_comm (sensorPrice ..)]
      exact (mixed h hs hr hb hd).congr fun t _ => congrArg (raw F _) (mul_comm ..)
    | sensor =>
      have ht := direct_test h P.wall (sensors hr p z)
      have he : (F.ρ^3)⁻¹ ^ 2 * (P.L+P.L) ≤ sensorPrice F (P.L+1) * sensorPrice F (P.L+1) := by
        unfold sensorPrice
        rw [← sq,mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg P.L]) (sq_nonneg _)
      exact (ht.mono (mul_le_mul_of_nonneg_right he h.nonneg)).series h.smooth h.base h.direction
        ((point_bounded h.smooth _).mul (point_bounded h.smooth _))

def connected (F : Frame) (f : Point 2 → ℝ) (X Y : Observable) :=
  raw F f (X*Y) * F.mass f - raw F f X * raw F f Y

theorem Mark.connected (hy : Mark F P r p Y N) (hz : Mark F P s z Z C)
    (hr : F.Ready P r) (hs : F.Ready P s) (h : Segment F f g B M)
    (hd : 10*(r+s) ≤ dist (F.position p) (F.position z)) :
    Series (8*N*C*M^2) (fun t => Expansion.connected F (affine f g (t/2))
      (Y (affine f g (t/2))) (Z (affine f g (t/2)))) := by
  have ht := ((hy.joint hz hr hs h hd).product (h.mass_series P.wall)).sub
    ((hy.single hr h).product (hz.single hs h))
  exact ht.mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
