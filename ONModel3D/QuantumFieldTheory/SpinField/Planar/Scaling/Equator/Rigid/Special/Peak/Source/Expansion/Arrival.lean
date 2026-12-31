module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Visit
import Mathlib.Tactic.Linarith

/-! Both endpoint lengths and local Hölder estimates are
tracked on the same filter as the aperture and normalization.
Construct one set of prices for the entire sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Rate edge pricing)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C t : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l v w : ℕ → ℝ} {φ : ℝ → ℝ} {z : ℕ → Site}
    {f g ω : ℕ → Point 2 → ℝ} {y : Point 2} {p q L : Point 2 → ℝ}

theorem Sites.cost (hs : Sites u F l v w z ω y L) (h : Route u F ν a r x l C φ) :
    ∃ D : ℝ, ∀ᶠ i in u, ∀ j ∈ ({0,z i} : Finset Site),
      |(F i).correction 1 j (ω i)/a i| ≤ D := by
  obtain ⟨M,_,hm⟩ := unit_charge h (w := ω) (p := 0) (s := L 0)
    (by simpa only [Pi.zero_apply,Frame.position_zero] using hs.origin)
  obtain ⟨N,_,hn⟩ := unit_charge h hs.other
  refine ⟨max M N,?_⟩
  filter_upwards [hm,hn] with i hi hj j he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact hi.trans (le_max_left ..)
  exact hj.trans (le_max_right ..)

theorem Along.local_cost (h : Along u F z B f g p q) (T : Rate ν) :
    ∃ σ ∈ Ioc (0:ℝ) T.E.α, ∃ H ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in u,
      ∀ t : ℝ, |t| ≤ 1 → ∀ k ∈ ({0,z i} : Finset Site),
        Cloud.Regular (affine (f i) (g i) t) ((F i).position k) σ H (exp (-j)) := by
  obtain ⟨α,ha,M,hm,b,hb,h₁⟩ := nearby h.zero h.shift
  obtain ⟨β,hc,N,hn,d,hd,h₂⟩ := nearby h.endpoint h.change
  have hs := lt_min (lt_min ha hc) T.E.test.gain
  refine ⟨_,⟨hs,min_le_right ..⟩,_,hm.trans (le_max_left M N),?_⟩
  filter_upwards [tendsto_exp_neg_atTop_nhds_zero.eventually_le_const hb,
    tendsto_exp_neg_atTop_nhds_zero.eventually_le_const hd,
    tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/34)]
    with j hj hj' hj''
  have he : 34*exp (-j) ≤ 1 := by linarith only [hj'']
  filter_upwards [h₁,h₂] with i hi hi' t ht k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · rw [Frame.position_zero]
    exact weaken (hi t ht) ((min_le_left ..).trans (min_le_left α β)) hm (le_max_left ..) hj he
  exact weaken (hi' t ht) ((min_le_left ..).trans (min_le_right α β)) hn (le_max_right ..) hj' he

theorem arrival (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hs : Sites u F l v w z ω y L) (hf : Along u F z B f g p q) :
    ∃ S : Schedule ν B, ∃ b > (0:ℝ), ∀ᶠ i in u, Line (F i) ((h.setup.state i).symm ▸ S)
      (a i) (l i) (r i) (x i) b (v i) (w i) (z i) (f i) (g i) (ω i) := by
  have hB := (hf.applied abs_one.le).exists.choose_spec.1.1.positive.le
  obtain ⟨P⟩ := pricing h.setup.free hB
  obtain ⟨T⟩ := Equator.Quiet.Profile.Insertion.rate h.setup.free
  obtain ⟨K,hK,hk⟩ := edge
  obtain ⟨N,R,hN⟩ := Equator.Quiet.Profile.Shield.separation ν
  obtain ⟨σ,hσ,H,hH,hh⟩ := hf.local_cost T
  obtain ⟨D,hD⟩ := hs.cost h
  obtain ⟨M,hm⟩ := hf.segment_limit h A
  let S : Schedule ν B := ⟨P,T,C,K,H,D,M,N,σ,hB,hk,hK,hH,hN.pos.le,hσ⟩
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul T.margin
  rw [mul_zero] at ht
  have he := ht.const_mul 8
  have hy := ht.const_mul 10000000
  rw [mul_zero] at he hy
  obtain ⟨j,hj,h₁,h₂⟩ := (hh.and ((he.eventually_le_const one_pos).and
    (hy.eventually_lt_const (norm_pos_iff.mpr hs.away)))).exists
  exact ⟨S,_,exp_pos (-j),visit (S := S) h hs.width hs.left hs.first hs.right hs.second
    hs.center h₁ (exp_pos (-j)) h₂ hN hm hD hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
