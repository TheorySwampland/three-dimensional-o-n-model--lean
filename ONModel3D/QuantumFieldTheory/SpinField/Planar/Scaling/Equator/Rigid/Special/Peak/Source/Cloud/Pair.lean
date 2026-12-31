module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Connected
import Mathlib.Tactic.Linarith

/-! The two holes can close at different rates, even along
the lattice sequence. Obtain a single shared separating wall
from the nonzero limiting separation, then shrink the cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion
open Critical Stress.Fixed
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {C B R : ℝ} {a r x l b c : ℕ → ℝ} {φ : ℝ → ℝ}
    {z : ℕ → Site} {g w : ℕ → Point 2 → ℝ}
    {f ω : Point 2 → ℝ} {y : Point 2}

theorem Route.separation (h : Route u F ν a r x l C φ) (T : Rate ν)
    (hf : ∀ᶠ i in u, PositiveSource (g i) B)
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y)) (hy : y ≠ 0) :
    ∀ᶠ j in atTop, ∃ A : ℝ, ∀ᶠ i in u,
      (F i).Pairing (g i) (z i) (T.margin*exp (-j)) (T.margin*exp (-j)) A := by
  obtain ⟨A,N,hN⟩ := Equator.Quiet.Profile.Shield.separation ν
  have ht := (tendsto_exp_neg_atTop_nhds_zero.const_mul T.margin).const_mul 10000000
  rw [mul_zero,mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (norm_pos_iff.mpr hy)] with j hj
  have hd := mul_pos (by linarith only [T.margin_ge] : 0 < T.margin) (exp_pos (-j))
  have h₁ := (tendsto_exp_atTop.comp h.setup.top).const_mul_atTop hd
  refine ⟨A,?_⟩
  filter_upwards [h.setup.smooth,hf,h₁.eventually_ge_atTop (N:ℝ),h₁.eventually_ge_atTop 1,
    hz.norm.eventually (le_mem_nhds hj)] with i hi hi' hn hu he
  exact Frame.pairing (F := F i) (by rw [h.setup.state]; exact h.setup.free) hi
    hi'.toCompactSource hi'.nonneg hN hn hu he

theorem Route.pair (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (he : ∀ᶠ i in u, Background R B (g i)) (hg : tracks u g f)
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y)) (hy : y ≠ 0)
    (h₀ : Tendsto (fun i => w i 0) u (𝓝 (ω 0)))
    (h₁ : Tendsto (fun i => w i ((F i).position (z i))) u (𝓝 (ω y)))
    (hx : Varies u g 0) (hy' : Varies u g (fun i => (F i).position (z i)))
    (hb : ∀ᶠ i in u, l i ≤ b i) (hb' : Tendsto b u (𝓝 0))
    (hc : ∀ᶠ i in u, l i ≤ c i) (hc' : Tendsto c u (𝓝 0)) :
    Tendsto (fun i => (F i).pair (b i) (c i) (z i) (g i) (w i) / a i^2)
        u (𝓝 (compactPair A φ f ω 0 y)) ∧
      Tendsto (fixedPair A φ f ω 0 y) shrinking (𝓝 (compactPair A φ f ω 0 y)) := by
  have hf := he.mono fun _ hi => hi.positive
  obtain ⟨P⟩ := pricing h.setup.free he.exists.choose_spec.1.positive.le
  obtain ⟨T⟩ := Equator.Quiet.Profile.Insertion.rate h.setup.free
  have hp : (fun i => (F i).position ((0 : ℕ → Site) i)) = 0 := by
    funext i
    exact Frame.position_zero _
  have hu₀ := h.endpoint P T (p := 0) (w := w) (t := ω 0) (s := f 0) hf
    (hg _ _ (by rw [hp]; exact tendsto_const_nhds))
    (by simpa only [Pi.zero_apply,Frame.position_zero] using h₀) (by rw [hp]; exact hx) hb hb'
  have hu₁ := h.endpoint P T hf (hg _ _ hz) h₁ hy' hc hc'
  obtain ⟨j,⟨_,hj⟩,⟨M,hM⟩,N,hN⟩ := ((h.separation T hf hz hy).and (hu₀.and hu₁)).exists
  exact compact_limit A h.setup he hg hz hy hj (hM.mono (le_max_left M N))
    (hN.mono (le_max_right M N))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
