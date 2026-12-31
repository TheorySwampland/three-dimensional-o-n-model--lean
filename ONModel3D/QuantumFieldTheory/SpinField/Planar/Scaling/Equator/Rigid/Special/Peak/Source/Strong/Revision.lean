module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exterior source change costs an arbitrary inverse power, multiplied by the two endpoint prices. -/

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


theorem revised {F : Frame} {a l : ℝ} {z : Site}
    (t : Account F a l z f ω M σ d b) (v : Account F a l z g ω M σ d b)
    (hp : Shield.Packing J N) (hw : Placement F (2*R) R floor K m f)
    (hR : 2 ≤ R) (hfg : f ≤ g) (he : ∀ p, ‖p‖ ≤ 12*R^2 → g p = f p)
    (hd : 0 < d) (hu : 10^8*d ≤ 1) (hl : l ∈ Ioc (0:ℝ) (1/4))
    (hi : 10^6 ≤ exp F.t) (hn : (N:ℝ) ≤ d*exp F.t) (hn' : 1 ≤ d*exp F.t)
    (hz : ‖F.position z‖+1 ≤ 2*R) :
    |Reading F a l z g ω - Reading F a l z f ω| ≤
      K/R^m * ((J+2)*(M/d^4)^2) := by
  have h₀ : 2*R ≤ 12*R^2 := by nlinarith only [hR]
  have h₁ := local_leg (ω := ω) (F := F) (z := 0) (a := a) hl.1
    (by rw [Frame.position_zero,norm_zero]; linarith only [h₀,hR,hl.2]) he
  have h₂ := local_leg (ω := ω) (z := z) (a := a) (F := F) hl.1
    (by linarith only [h₀,hz,hl.2]) he
  have h₃ := v.left.full
  rw [h₁] at h₃
  rw [Reading,Reading,h₁,h₂]
  exact change hw t.free t.source v.source hfg (by linarith only [hR]) (by linarith only [hR])
    (fun p hp => he _ (by linarith only [hp])) hp
    (Nat.cast_le.mp ((show (N:ℝ) ≤ 8*d*exp F.t by linarith only [hn,hn']).trans (Nat.le_ceil _)))
    hd (by linarith only [hu]) hi hz hn' t.lower t.left.full t.right.full h₃

theorem revision (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hM : 1 ≤ M) (e : Bills u F a l H M σ) (hs : Screens u F floor) (m : ℕ) :
    ∃ D > (0:ℝ), ∃ R₀ ≥ (2:ℝ), ∀ R ≥ R₀, ∀ s ∈ Ioc (0:ℝ) 1,
      ∀ {f g ω : Point 2 → ℝ} {y : Point 2}, Check f ω H y → Check g ω H y →
      ‖y‖ ∈ Icc s R → f ≤ g → (∀ p, ‖p‖ ≤ 12*R^2 → floor ≤ g p ∧ g p = f p) →
      |compactPair A φ g ω 0 y - compactPair A φ f ω 0 y| ≤ D/R^m/s^8 := by
  obtain ⟨K,hK,B,hB,hk⟩ := hs m
  obtain ⟨J,N,hJ⟩ := Shield.packing ν
  have hj := hJ.pos
  refine ⟨K * (J+2) * (M^5)^2,by positivity,max 2 B,le_max_left ..,?_⟩
  intro R hR s hs' f g ω y t v hy hfg he
  obtain ⟨hr,hr'⟩ := max_le_iff.mp hR
  have hy' := norm_pos_iff.mp (hs'.1.trans_le hy.1)
  let z i := Lattice.siteAt (F i) y
  have hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  obtain ⟨d,hd,hu,hd',_,_,_,ht⟩ := accounts h e hs' hy.1 hz
  have hh := price_le hM hd hs'.1 hd'
  have ha := tendsto_exp_atTop.comp h.setup.top
  have ha' := ha.const_mul_atTop hd
  refine le_of_tendsto ((v.limit h A hz hy').sub (t.limit h A hz hy')).abs ?_
  filter_upwards [ht t,ht v,hk R hr' (2*R) (by linarith only [hr]),
    (tendsto_natCast_atTop_atTop.mono_left h.setup.large).eventually_ge_atTop (12*R^2),
    ha.eventually_ge_atTop (10^6),ha'.eventually_ge_atTop N,ha'.eventually_ge_atTop 1,
    hz.norm.eventually_le_const (show ‖y‖ < 2*R-1 by linarith only [hy.2,hr]),
    h.slice,h.hole.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with i hi hi' hk' hn hu' hj' hl hz' hw hl'
  have h₁ := hk' hi.source (fun p hp => by
    have hp' : ‖p‖ ≤ 12*R^2 := by linarith only [hp]
    rw [in_window (hp'.trans hn),← (he p hp').2]
    exact (he p hp').1)
  have h₂ : Optics.window f i ≤ Optics.window g i :=
    fun p => mul_le_mul_of_nonneg_right (hfg p) (cut_mem _ _).1
  have h₃ : ∀ p, ‖p‖ ≤ 12*R^2 → Optics.window g i p = Optics.window f i p := by
    intro p hp
    rw [in_window (hp.trans hn),in_window (hp.trans hn),(he _ hp).2]
  refine (revised hi hi' hJ h₁ hr h₂ h₃ hd (hu.trans hs'.2)
    ⟨(exp_pos _).trans_le hw.scale,hl'⟩ hu' hj' hl (by linarith only [hz'])).trans ?_
  calc
    _ ≤ K/R^m * ((J+2)*(M^5/s^4)^2) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
