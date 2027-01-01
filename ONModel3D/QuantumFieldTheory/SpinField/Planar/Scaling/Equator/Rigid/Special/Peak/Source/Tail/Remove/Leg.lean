module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Exterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The central counterterm is unchanged by any of the macroscopic source truncations. At the other end the scalar has no counterterm. -/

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
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile.Insertion (dyadic dyadicCost dyadicCost_ge)
open Outer (hole index)
open Band (Thin Guard Allow)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Remove

variable {X Y : Observable} {J W G R₀ : ℝ}

theorem distant_leg (h : ∀ y, dist y (F.position z) ≤ 1/100 → f y = 0)
    (hv : 0 < v) (hs : 4*v ≤ 1/100) :
    Cloud.leg F a v z f ω = shift z (Reference.scalar F a) := by
  have he : F.removed v z f = 0 := by
    funext y
    rcases le_total (dist y (F.position z)) (1/100) with hy|hy
    · simp [Frame.removed,h _ hy]
    rw [dist_eq_norm] at hy
    simp [Frame.removed,cut_zero hv (hs.trans hy)]
  have hh := h (F.position z) (by simp)
  rw [Cloud.leg,Reference.scalar,QFTInfra.LatticeMaximalCorrelation.shift_smul]
  funext σ
  simp [Frame.insert,hh,he,Source.Insertion.field_zero]

theorem central_leg (h : Line F S a l q x b u v z f 0 ω)
    (hz : ‖F.position z‖ = R) (hr : 10^8 ≤ R)
    (hd : S.T.margin*b ≤ 1/10^9) :
    Charged F f z (Cloud.leg F a u 0 f ω) (S.full*b^(-(4:ℝ))) R := by
  have hb := h.range.1.1
  have hl : b ≤ S.T.margin*b := by linarith only [hb,S.T.margin_mul hb.le]
  have hi := F.region_mono 0 hd
  refine ⟨(physical h (by simp) h.left).extend hi,fun s hs => ?_⟩
  have hf := h.segment.positive 0 (by norm_num)
  have hg := h.regular 0 (by norm_num) 0 (by simp)
  simp only [affine,zero_smul,add_zero] at hf hg
  let g := F.removed s 0 (Outer.field F R z f)
  have h₁ : ∀ y, ‖y‖ ≤ 1 → g y = f y := by
    intro y hy
    have he : 4 * hole R ≤ ‖y-F.position z‖ := by
      have ht := norm_le_norm_sub_add (F.position z) y
      rw [norm_sub_rev,hz] at ht
      unfold hole
      linarith only [ht,hr,hy]
    have hp : 0 < hole R := by unfold hole; linarith only [hr]
    simp [g,Outer.field,Frame.removed,Frame.blank,Frame.position_zero,
      cut_one (zero_lt_one.trans_le hs) (hy.trans hs),cut_zero hp he]
  have h₂ : Cloud.Regular g (F.position 0) S.σ S.H b := by
    intro y hy
    have hy' := hy
    rw [Frame.position_zero,dist_zero_right] at hy'
    rw [h₁ _ (by linarith only [hy',hl,hd]),h₁ _ (by simp [Frame.position_zero])]
    exact hg y hy
  rw [← Strong.local_leg (h.ready.positive.trans_le h.left.1)
    (by rw [Frame.position_zero,norm_zero]; linarith only [h.left.2,hl,hd]) h₁]
  exact (Expansion.comparison h.slice h.ready rfl h.small S.exponent h.slow S.edge S.pos
    ((hf.blank F (hole R) z).removed F s 0) S.holder h₂ (h.unit _ (by simp)) h.left).1.extend hi

theorem pair (h : Line F S a l q x b u v z f 0 ω)
    (hd : S.T.margin*b ≤ 1/10^9)
    (hc : Chain F f z (Reference.scalar F a) B M R A C N ε D S.M p)
    (hx : S.full*b^(-(4:ℝ)) ≤ R^(2*ε))
    (hs : Small A C N ε D S.M p R) :
    |F.pair u v z f ω / a^2| * S.M^2 ≤ R^(-4-12*ε) := by
  have he := central_leg h hc.distance hc.far hd
  have ht := S.T.margin_mul h.range.1.1.le
  rw [Cloud.pair_leg,distant_leg hc.zero (h.ready.positive.trans_le h.right.1)
    (by linarith only [h.right.2,ht,hd])]
  exact covariance hc ⟨he.here.mono hx,fun s hs => (he.inner s hs).mono hx⟩ hs

end Remove

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
