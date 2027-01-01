module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An integrable loss below unit separation for the uncentered pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}


def cost {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (C G : ℝ) :=
  let U := restoreUnit S.P S.T C S.K 1 S.σ G S.η S.μ δ
  joinCost S.D U U (S.P.A*(64^4*C*S.μ^(-(3+S.η)))) ((8*S.W)^(9/4:ℝ)*S.P.C) 0 0

theorem small (h : F.Near S C a q x l u v r 1 G f ω)
    (hB : 1 ≤ B) (hd : d ∈ Ioc (0:ℝ) 1)
    (hz : ‖F.position z‖ ∈ Icc r (2*r))
    (hv : ∀ y, ‖y‖ ≤ 6 → f y ≤ d)
    (hh : ∀ j : Site, ‖F.position j‖ ≤ 2*r → ∀ y, dist y (F.position j) ≤ 1 →
      |f y - f (F.position j)| ≤ d * dist y (F.position j)^S.σ) :
    |F.mean f (F.insert u 0 f ω * F.insert v z f ω) -
        F.mean f (F.mask (S.W*r) 0 f (F.interaction z))| ≤
      d * (cost S C G*a^2*r^(-(15/4+2*S.η))) := by
  have hm : S.μ ∈ Ioc (0:ℝ) 1 := ⟨S.fraction.1,S.fraction.2.trans (by unfold δ; norm_num)⟩
  have ha := h.start_point.scalar_bound h.radius hm h.rate
  have ha' := (ha.left S.P.wall.pos.le).change (mul_assoc _ _ _).symm rfl
  have hw : 0 < S.W := lt_of_lt_of_le (by norm_num) S.wide.2
  have hj := (RadiusBound.scale h.radius.1 (by positivity : 0 ≤ 8*S.W) (9/4)).right
    S.P.field.positive.le
  rw [mul_assoc (8:ℝ)] at hj
  have hM := RadiusBound.constant r (le_refl (0:ℝ))
  have h₃ := joinCost_bound h.radius S.small.1.le S.separate.pos.le
    (h.restored h.at_origin) (h.restored hz.2) ha' hj hM hM
  refine (compare h hB hd hz hv hh).trans (mul_le_mul_of_nonneg_left (h₃.le.trans_eq ?_) hd.1.le)
  unfold cost joinCost
  ring

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
