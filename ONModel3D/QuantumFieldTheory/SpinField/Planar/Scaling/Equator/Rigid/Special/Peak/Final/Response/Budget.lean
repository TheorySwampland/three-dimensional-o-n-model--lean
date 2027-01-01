module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Shell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A decaying perturbation belongs to a finite mixture of bounded local sources.
The estimate is uniform under translation of its center. -/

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


open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Source.Lattice (siteAt site_measurable)

namespace Mixture


def piece (F : Frame) (c : Point 2) (z : Site) : Set (Point 2) :=
  {y | siteAt (frame F) (y-c) = z}

theorem measurable_piece (F : Frame) (c : Point 2) (z : Site) :
    MeasurableSet (piece F c z) :=
  (site_measurable (frame F) |>.comp (measurable_id.sub measurable_const))
    (measurableSet_singleton z)

theorem inside (hρ : F.ρ ≤ 1/4) (ht : exp (-F.t) ≤ 1/4) (c : Point 2) (i : Site) :
    ∃ z, ∀ y ∈ piece F c i, F.Covers y (move z (box ⌈1*exp F.t⌉₊)) := by
  let p := (frame F).position i + c
  refine ⟨siteAt F p,fun y hy j hj => ?_⟩
  rw [F.moved_iff]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (Nat.le_ceil _)
  have hd : dist p y ≤ 1/4 := by
    rw [show dist p y = dist ((frame F).position i) (y-c) by
      rw [dist_eq_norm, dist_eq_norm]; unfold p; congr 1; abel]
    change siteAt (frame F) (y-c) = i at hy
    rw [← hy]
    exact offset F _
  have he : dist (F.position (siteAt F p)) p ≤ exp (-F.t) := F.position_dist p
  linarith only [hρ,ht,hj,hd,he,dist_triangle (F.position j) y p,
    dist_triangle (F.position j) p (F.position (siteAt F p)),dist_comm p y,
    dist_comm p (F.position (siteAt F p))]

theorem budget (hρ : F.ρ ≤ 1/4) (ht : exp (-F.t) ≤ 1/4) (hc : HasCompactSupport g)
    (c : Point 2) (hB : 13568 ≤ B) (hb : ∀ y, g y ≤ ((1 + ‖y-c‖)^4)⁻¹) :
    Mixture F B g := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.exists_norm_le
  let n := ⌈4*(R+‖c‖)+1⌉₊
  let W := ∑ i ∈ box n, fee i
  have hW : 0 < W := sum_pos (fun i _ => fee_pos i)
    ⟨0, mem_box_norm.mpr (by simp)⟩
  refine ⟨Site, box n,fun i => fee i / W,piece F c,
    fun i _ => ⟨div_pos (fee_pos i) hW,measurable_piece ..⟩,
    by rw [← sum_div]; exact div_self hW.ne',?_,?_,fun i _ => inside hρ ht c i⟩
  · intro y hy
    refine ⟨siteAt (frame F) (y-c),⟨mem_box_norm.mpr ?_,rfl⟩,fun i hi => Eq.symm hi.2⟩
    refine (cell_norm F _).trans (le_trans ?_ (Nat.le_ceil _))
    linarith only [norm_sub_le y c,hR y (subset_tsupport g hy)]
  intro i _ y hy
  change siteAt (frame F) (y-c) = i at hy
  have hp := fee_pos i
  have h₁ : W ≤ 53 := (fee_sum n).trans (sub_le_self _ (by positivity))
  refine (hb y).trans (le_trans (b := 256*fee i) ?_ ?_)
  · unfold fee
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,show (256:ℝ) = 4^4 by norm_num,← mul_pow]
    have hi := cell_norm F (y-c)
    rw [hy] at hi
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [div_mul_eq_mul_div,le_div_iff₀ hW,mul_comm 256,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

end Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
