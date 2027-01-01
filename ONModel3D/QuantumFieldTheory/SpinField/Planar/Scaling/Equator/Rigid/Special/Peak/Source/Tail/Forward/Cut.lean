module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Forward.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both the scalar and the last magnetic point are masked on a prescribed comparison scale. Their coefficient bound is unchanged at the endpoint of the real segment. -/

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
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed (IsBoundedObservable)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Expansion (bill bulk spin corrected budget)
open Source.Insertion (point_bounded)
open StatisticalMechanics

theorem post (h : F.Ready P r) (hd : r ≤ d) {X : Observable}
    (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site)) (z : Site) :
    Post F P d z (fun f => F.mask r z f (shift z X)) (bill F P r X) := by
  obtain ⟨hl,hq⟩ := (h.segment le_rfl le_rfl h.small).fits le_rfl z hx hs
  exact ⟨r,hd,h,⟨z,_,X,hl,hx,hs⟩,hq,rfl,rfl,rfl⟩

theorem pole (h : Line F S a l q x b u v z f g ω) {j : Site} (hj : j ∈ ({0,z} : Finset Site))
    (hw : w ∈ Icc l b) (hr : r ∈ Icc l b) :
    Pole F S.P b j (corrected F a (max w r) r j ω) (S.high*r^(-(7:ℝ))) := by
  have ht : max w r ∈ Icc l b := ⟨hr.1.trans (le_max_right ..),max_le hw.2 hr.2⟩
  have hs := h.range.2
  have h₀ := h.ready.extend hr.1 (by linarith only [hs,hr.2])
  have h₁ : Post F S.P b j (spin F r j) (bill F S.P r (F.point 0)) :=
    post h₀ hr.2 (point_bounded h₀.smooth _)
      (Frame.point_support h₀.smooth (h₀.point ⟨h₀.room,le_rfl⟩).1) j
  have h₂ := h.ready.extend ht.1 (by linarith only [ht.2,hs])
  have hp := h.transition ht
  have h₃ : Post F S.P b j (bulk F a (max w r) j) (bill F S.P (max w r) (a⁻¹ • F.A)) :=
    post h₂ ht.2 (hp.prepared.scalar.bounded.smul _) (fun _ _ e =>
      congrArg (a⁻¹ * ·) (hp.prepared.inner_scalar e)) j
  have hc := Expansion.counter_le h.slice (h.unit j hj) ⟨hr.1,le_max_right w r⟩
    (ht.2.trans h.range.1.2) S.T
  exact ⟨_,_,_,_,_,h₃,h₁,Expansion.budget_le h₂ hp h.slice.size h₀.positive
    (le_max_right ..) S.field (Expansion.spin_le h₀) h₁.posted.nonneg hc,fun _ => rfl⟩

theorem cut_series (h : Line F S a l q x b u v z f 0 ω)
    (hw : Window F S.P f g S.M) (hr : r ∈ Icc l b) :
    Series ((8*S.high^2*(turn S.P S.M)^2) * r^(-(14:ℝ)))
      (adjusted F a u v z f g ω 0 r) := by
  have hx := pole h (by simp) h.left hr (j := 0)
  have hy := pole h (by simp) h.right hr (j := z)
  refine ((hx.series hy hw h.distance).mono ?_).congr fun t _ => ?_
  · have hp := h.ready.positive.trans_le hr.1
    rw [show r^(-(14:ℝ)) = (r^(-(7:ℝ)))^2 by rw [← rpow_mul_natCast hp.le]; norm_num]
    exact le_of_eq (by ring)
  rw [adjusted,zero_mul,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
