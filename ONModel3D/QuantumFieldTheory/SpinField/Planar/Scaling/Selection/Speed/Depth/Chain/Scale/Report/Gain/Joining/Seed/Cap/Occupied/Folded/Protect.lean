module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Full
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inside a hemisphere the native length factor is between
one half and one. A twofold margin transfers both alternatives
of the protected tree, including a ball inside a hollow chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open Finset Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {x y : Item} {A B D : ℝ} {z : Atlas.Space} {v : Network.Flow.Family}

theorem hemisphere {p : Point 2} (hp : QFTInfra.Foundation.radius p ≤ 2) :
    1/2 ≤ Atlas.unit p := by
  rw [Atlas.unit,le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (Mobius.radius_nonneg _) hp 2]

theorem last_le (hd : 0 ≤ D) (hB : 1 ≤ B) (x : Item) :
    D * (Atlas.unit x.center * x.last B) ≤ D*x.last B :=
  mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (x.last_pos hB).le (Atlas.unit_le _)) hd

theorem apart (hd : 0 ≤ D) (ha : 2*D ≤ A) (hb : 1 ≤ B)
    (hx : 1/2 ≤ Atlas.unit x.center) (hy : 1/2 ≤ Atlas.unit y.center)
    (h : Apart A B x y) (z : Atlas.Space) :
    D * (Atlas.unit x.center * x.last B) + D * (Atlas.unit y.center * y.last B) <
      dist (Atlas.chart z x.center) (Atlas.chart z y.center) := by
  have hh : (1/2:ℝ) ≤ Real.sqrt (Atlas.unit x.center * Atlas.unit y.center) := by
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_pos (Atlas.unit_pos _) (Atlas.unit_pos _)).le,pow_two]
    exact mul_le_mul hx hy (by norm_num) (Atlas.unit_pos _).le
  rw [Atlas.chart_dist]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hh (Mobius.radius_nonneg _))
  unfold Apart at h
  linarith only [h,last_le hd hb x,last_le hd hb y,
    mul_le_mul_of_nonneg_right ha (x.last_pos hb).le,
    mul_le_mul_of_nonneg_right ha (y.last_pos hb).le]

theorem hole (hd : 0 < D) (ha : 2*D ≤ A) (hy : 1/2 ≤ Atlas.unit y.center) :
    y.hole A ≤ Atlas.unit y.center * y.hole D := by
  cases y with
  | inl _ =>
    change (0:ℝ) ≤ _ * 0
    rw [mul_zero]
  | inr y =>
    change y.2.1.val/A ≤ Atlas.unit y.1 * (y.2.1.val/D)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (div_pos y.2.1.property hd).le)
    rw [← mul_div_assoc,show (1:ℝ)/2 * y.2.1.val / D = y.2.1.val/(2*D) by ring]
    exact div_le_div_of_nonneg_left y.2.1.property.le (by positivity) ha

theorem within (hd : 0 < D) (ha : 2*D ≤ A) (hb : 1 ≤ B)
    (hy : 1/2 ≤ Atlas.unit y.center) (h : Within A B x y) (z : Atlas.Space) :
    dist (Atlas.chart z x.center) (Atlas.chart z y.center) +
      D * (Atlas.unit x.center * x.last B) < Atlas.unit y.center * y.hole D := by
  refine lt_of_le_of_lt (add_le_add (Atlas.chart_short z _ _) (last_le hd.le hb x)) ?_
  unfold Within at h
  have hm := mul_le_mul_of_nonneg_right
    (show D ≤ A by linarith only [ha,hd]) (x.last_pos hb).le
  exact ((add_le_add le_rfl hm).trans_lt h).trans_le (hole hd ha hy)

theorem full_single (hz : ‖z‖ = 1) (ha : 2*M.guard ≤ A)
    (hl : Legal A F.ratio.val v.2) (ht : F.Tuned v)
    (hx : ∀ i, QFTInfra.Foundation.radius (v.2 i).center ≤ 2)
    (hs : ∀ i, M.guard*(v.2 i).last F.ratio.val ≤ 1) :
    Full M (Graph.single z hz v) := by
  have hd := zero_lt_one.trans_le M.guard_pos
  have hu (i) := hemisphere (hx i)
  have hh (i) := (last_le hd.le F.ratio_ge (v.2 i)).trans (hs i)
  refine ⟨⟨?_,?_,hh⟩,ht,fun i _ => hx i⟩
  · intro i j hij
    exact (hl hij).imp (fun h => apart hd.le ha F.ratio_ge (hu i) (hu j) h z)
      (Or.imp (fun h => within hd ha F.ratio_ge (hu j) h z)
        (fun h => within hd ha F.ratio_ge (hu i) h z))
  intro i
  refine (hh i).trans ?_
  change 1 ≤ dist (Atlas.chart z (v.2 i).center) (-z)
  rw [← sq_le_sq₀ zero_le_one dist_nonneg,Atlas.Gap.pole_sq hz]
  linarith only [hu i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
