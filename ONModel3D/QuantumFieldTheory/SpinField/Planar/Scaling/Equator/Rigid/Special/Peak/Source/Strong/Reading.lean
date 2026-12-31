module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass to the continuum with both charges at the same radius. The choices of wall and price precede the choice of test and moving leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}


structure Check (f ω : Point 2 → ℝ) (H : ℝ) (y : Point 2) : Prop where
  left : Test f ω H 0
  right : Test f ω H y

def Reading (G : Frame) (a l : ℝ) (z : Site) (f ω : Point 2 → ℝ) :=
  G.covariance f (leg G a l 0 f ω) (leg G a l z f ω)

structure Account (G : Frame) (a l : ℝ) (z : Site) (f ω : Point 2 → ℝ)
    (M σ d b : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi G.ν
  smooth : 0 < G.ρ
  source : PositiveSource f ceiling
  lower : 10^7*d ≤ ‖G.position z‖
  left : Invoice G a l 0 f ω M σ d b
  right : Invoice G a l z f ω M σ d b

theorem Account.bound {G : Frame} {a l : ℝ} {z : Site}
    (e : Account G a l z f ω M σ d b) (hp : G.Pairing f z d d K) :
    |Reading G a l z f ω| ≤ K*(M/d^4)*(M/d^4) :=
  hp.cov e.left.full e.right.full

theorem Check.limit (t : Check f ω H y) (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y)) (hy : y ≠ 0) :
    Tendsto (fun i => Reading (F i) (a i) (l i) (z i) (Optics.window f i) ω)
      u (𝓝 (compactPair A φ f ω 0 y)) :=
  (Near.pair_limit h A t.left.whole (fun y => (t.left.bounded y).1)
    t.left.smooth t.left.continuous hz hy).congr fun _ => Cloud.pair_leg ..

theorem accounts (h : Route u F ν a r x l C φ) (e : Bills u F a l H M σ)
    (hs : s ∈ Ioc (0:ℝ) 1) (hy : s ≤ ‖y‖)
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y)) :
    ∃ d > (0:ℝ), 10^8*d ≤ s ∧ s ≤ M*d ∧
    ∃ b > (0:ℝ), d ≤ M*b ∧ ∀ {f ω : Point 2 → ℝ},
    Check f ω H y → ∀ᶠ i in u, Account (F i) (a i) (l i) (z i) (Optics.window f i) ω M σ d b := by
  obtain ⟨d,hd,h₁,h₂,b,hb,h₃,h₄⟩ := e s hs
  refine ⟨d,hd,h₁,h₂,b,hb,h₃,?_⟩
  intro f ω t
  have h₀ : Tendsto (fun i => (F i).position 0) u (𝓝 0) := by simp [Frame.position_zero]
  filter_upwards [h.setup.smooth,h₄ t.left (z := 0) h₀,h₄ t.right hz,
    hz.norm.eventually_const_le (show 10^7*d < ‖y‖ by linarith only [hy,hd,h₁])]
    with i hi ha hb' ht
  exact ⟨by rw [h.setup.state i]; exact h.setup.free,hi,t.left.positive i,ht,ha,hb'⟩

theorem pairings (h : Route u F ν a r x l C φ) (hp : Shield.Separation K N) (hd : 0 < d) :
    ∀ᶠ i in u, ∀ {z : Site} {f : Point 2 → ℝ}, PositiveSource f ceiling →
      10^7*d ≤ ‖(F i).position z‖ → (F i).Pairing f z d d K := by
  have ht := (tendsto_exp_atTop.comp h.setup.top).const_mul_atTop hd
  filter_upwards [ht.eventually_ge_atTop N,ht.eventually_ge_atTop 1,h.setup.smooth]
    with i hi hi' hρ
  intro z f hf hz
  exact Frame.pairing (by rw [h.setup.state i]; exact h.setup.free)
    hρ hf.toCompactSource hf.nonneg hp hi hi' (by linarith only [hz])

theorem price_le (hM : 1 ≤ M) (hd : 0 < d) (hs : 0 < s) (he : s ≤ M*d) :
    M/d^4 ≤ M^5/s^4 := by
  rw [div_le_div_iff₀ (pow_pos hd 4) (pow_pos hs 4)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le he 4)
    (zero_le_one.trans hM)).trans_eq ?_
  ring

theorem rough (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hp : Shield.Separation K N) (hM : 1 ≤ M) (e : Bills u F a l H M σ)
    (hs : s ∈ Ioc (0:ℝ) 1) (hy : s ≤ ‖y‖) (t : Check f ω H y) :
    |compactPair A φ f ω 0 y| ≤ K * (M^5/s^4)^2 := by
  let z i := Lattice.siteAt (F i) y
  have hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  obtain ⟨d,hd,_,he,_,_,_,ht⟩ := accounts h e hs hy hz
  have hh := price_le hM hd hs.1 he
  refine le_of_tendsto (t.limit h A hz (norm_pos_iff.mp (hs.1.trans_le hy))).abs ?_
  filter_upwards [ht t,pairings h hp hd] with i hi hu
  refine (hi.bound (hu hi.source hi.lower)).trans ?_
  rw [sq,← mul_assoc]
  have hk := hp.pos
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
