module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Physical.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Around both insertions the direction vanishes, so even on the signed segment the original local estimates apply. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
open Source.Lattice (ChartData chartDecay chartDecay_pos)
open Source.Insertion (driveTest)

open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Physical

variable {W : Lattice.Window} {U : ℝ} {dω : Point 2 → ℝ}

namespace Arc

variable (h : Arc F W M C r ω dω)

theorem unchanged {y : Point 2} (hy : dω y = 0) (t : ℝ) :
    trial F W C ω dω t y = F.source (cut W.f) ω y := by
  simp [trial,affine,variation,driveTest,hy]

include h

theorem regular (hb : 34*b ≤ 1) (hσ : σ ≤ 1) {p : Point 2}
    (hz : ∀ y, dist y p ≤ 34*b → dω y = 0) (hp : dω p = 0) (t : ℝ) :
    Cloud.Regular (trial F W C ω dω t) p σ (C*chartDecay p) b := by
  intro y hy
  rw [unchanged (hz y hy),unchanged hp]
  have hu := hy.trans hb
  have hc := zero_lt_one.trans_le h.unit
  have he := chartDecay_pos p
  rcases (dist_nonneg (x := y) (y := p)).eq_or_lt with ha|ha
  · rw [dist_eq_zero.mp ha.symm,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (rpow_nonneg dist_nonneg _)
  exact (h.data.variation y p hu).trans (mul_le_mul_of_nonneg_left
    ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_ge ha hu hσ))
    (mul_nonneg hc.le he.le))

theorem patch (hs : Stage F S z ω a l q x b u v R ε)
    (hb : (2*C)*2^(17/4:ℝ) ≤ B) (hr : 34*b < r) (hR : C+1 < R)
    (hh : C ≤ S.H) (hm : Mass F W B U) (hu : U ≤ S.M) (hc : turn S.P U ≤ S.M)
    (ht : |t| ≤ 1) : Middle.Patch F S z (trial F W C ω dω t) (2*C) U b R := by
  have hp := zero_lt_one.trans_le h.unit
  have he : 2*C ≤ B := (le_mul_of_one_le_right (by positivity)
    (one_le_rpow (by norm_num) (by norm_num))).trans hb
  have hd : 34*b ≤ 1 := by linarith only [hs.aperture.2]
  have hσ : S.σ ≤ 1 := by linarith only [S.exponent.2,S.T.E.test.small]
  have hz : C+1 < ‖F.position z‖ := hs.distance.symm ▸ hR
  refine ⟨h.positive ht he,h.thin ht,by positivity,hb,h.mass ht he hm,hu,hc,?_,?_⟩
  · rw [Frame.position_zero]
    have hj := h.regular hd hσ (p := 0)
      (fun y hy => h.data.zero ((dist_zero_right y) ▸ hy.trans_lt hr))
      (h.data.zero (by rw [norm_zero]; linarith only [hr,hs.aperture.1])) t
    intro y hy
    have hj' := hj y hy
    simp only [chartDecay,norm_zero,add_zero,one_rpow,mul_one] at hj'
    exact hj'.trans (mul_le_mul_of_nonneg_right hh (rpow_nonneg dist_nonneg _))
  · have hj := h.regular hd hσ (p := F.position z)
      (fun y hy => h.data.remote hz (by rw [← dist_eq_norm]; exact hy.trans hd))
      (h.data.remote hz (by simp)) t
    intro y hy
    have ha : 0 < R := by linarith only [hs.far]
    have hk : chartDecay (F.position z) ≤ dose R := by
      rw [chartDecay,hs.distance]
      exact rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num)
    exact (hj y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hh hk (chartDecay_pos _).le S.holder) (rpow_nonneg dist_nonneg _))

end Arc

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
