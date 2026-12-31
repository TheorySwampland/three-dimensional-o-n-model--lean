module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Pair
import Mathlib.Tactic.Linarith

/-! Choose a common separating wall on a physical sequence.
The wall is uniform over all parameters of the line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ} {S : Schedule ν B}
    {L : ℕ} {b : ℝ}

theorem realize {G : Frame} (he : G.ν = ν) {a q x l v w : ℝ}
    {z : Site} {f g ω : Point 2 → ℝ}
    (h : Slice G S.C a q x l) (hp : Prepared S.P G l)
    (hρ : G.ρ = l^2) (hq : q ≤ S.σ/2)
    (hv : v ∈ Icc l b) (hw : w ∈ Icc l b)
    (hs : 8*(S.T.margin*b) ≤ 1) (hb : 0 < b)
    (hL : Shield.Separation S.N L)
    (hl : (L:ℝ) ≤ S.T.margin*b*exp G.t) (hu : 1 ≤ S.T.margin*b*exp G.t)
    (hz : 10000000*(S.T.margin*b) ≤ ‖G.position z‖)
    (ha : Segment G f g B S.M)
    (hd : ∀ p ∈ ({0,z} : Finset Site), |G.correction 1 p ω/a| ≤ S.D)
    (hr : ∀ t : ℝ, |t| ≤ 1 → ∀ p ∈ ({0,z} : Finset Site),
      Cloud.Regular (affine f g t) (G.position p) S.σ S.H b) :
    Line G (he.symm ▸ S) a l q x b v w z f g ω := by
  subst ν
  refine ⟨ha,h,⟨hp.time,hp.smooth,hp.fine,hp.room,hp.small⟩,hq,hρ,hv,hw,hs,?_,hd,?_,hr⟩
  · rw [Frame.position_zero,dist_zero_left]
    linarith only [S.T.margin_mul hb.le,hz,hb]
  intro t ht
  exact Frame.pairing ha.free hp.smooth (ha.positive _ ht).toCompactSource
    (ha.positive _ ht).nonneg hL hl hu hz

variable {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l v w : ℕ → ℝ} {φ : ℝ → ℝ} {z : ℕ → Site}
    {f g ω : ℕ → Point 2 → ℝ} {y : Point 2}

theorem visit (h : Route u F ν a r x l S.C φ) (hρ : ∀ᶠ i in u, (F i).ρ = l i^2)
    (hv : ∀ᶠ i in u, l i ≤ v i) (hv' : Tendsto v u (𝓝 0))
    (hw : ∀ᶠ i in u, l i ≤ w i) (hw' : Tendsto w u (𝓝 0))
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y))
    (hs : 8*(S.T.margin*b) ≤ 1) (hb : 0 < b)
    (hy : 10000000*(S.T.margin*b) < ‖y‖) (hL : Shield.Separation S.N L)
    (ha : ∀ᶠ i in u, Segment (F i) (f i) (g i) B S.M)
    (hd : ∀ᶠ i in u, ∀ p ∈ ({0,z i} : Finset Site), |(F i).correction 1 p (ω i)/a i| ≤ S.D)
    (hr : ∀ᶠ i in u, ∀ t : ℝ, |t| ≤ 1 → ∀ p ∈ ({0,z i} : Finset Site),
      Cloud.Regular (affine (f i) (g i) t) ((F i).position p) S.σ S.H b) :
    ∀ᶠ i in u, Line (F i) ((h.setup.state i).symm ▸ S)
      (a i) (l i) (r i) (x i) b (v i) (w i) (z i) (f i) (g i) (ω i) := by
  have h₀ := mul_pos (by linarith only [S.T.margin_ge] : 0 < S.T.margin) hb
  have h₁ := (tendsto_exp_atTop.comp h.setup.top).const_mul_atTop h₀
  filter_upwards [h.slice,h.prepared S.P,hρ,h.power.eventually_le_const (half_pos S.exponent.1),
    hv,hv'.eventually_le_const hb,hw,hw'.eventually_le_const hb,h₁.eventually_ge_atTop (L:ℝ),
    h₁.eventually_ge_atTop 1,hz.norm.eventually_const_le hy,ha,hd,hr]
    with i hi hp hρ' hq hv₁ hv₂ hw₁ hw₂ hl hu hz' ha' hd' hr'
  exact realize (S := S) (h.setup.state i) hi hp hρ' hq ⟨hv₁,hv₂⟩ ⟨hw₁,hw₂⟩ hs hb
    hL hl hu hz' ha' hd' hr'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
