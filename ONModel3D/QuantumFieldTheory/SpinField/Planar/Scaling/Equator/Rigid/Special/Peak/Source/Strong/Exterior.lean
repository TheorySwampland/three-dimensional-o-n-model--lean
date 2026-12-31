module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use screens to separate endpoints or to change an exterior source. Both versions are uniform in the separation and in the continuous optical length. -/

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

variable {L : ℝ}

theorem in_window {y : Point 2} {i : ℕ} (hi : ‖y‖ ≤ i) :
    Optics.window f i y = f y := by
  rw [Optics.window,cut_one (by positivity) (hi.trans (le_add_of_nonneg_right zero_le_one)),mul_one]

theorem local_leg {F : Frame} {a l : ℝ} {z : Site} (hl : 0 < l)
    (hz : ‖F.position z‖ + 4*l ≤ L) (he : ∀ y, ‖y‖ ≤ L → g y = f y) :
    leg F a l z g ω = leg F a l z f ω := by
  have hr : F.removed l z g = F.removed l z f := by
    funext p
    rw [Frame.removed,Frame.removed]
    by_cases hp : ‖p‖ ≤ L
    · rw [he p hp]
    rw [cut_zero hl (by linarith only [hp,hz,norm_le_norm_sub_add p (F.position z)] :
      4*l ≤ ‖p-F.position z‖),mul_zero,mul_zero]
  rw [leg,leg,Frame.insert,Frame.insert,hr,he _ (by linarith only [hl,hz])]

theorem outside (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hM : 1 ≤ M) (e : Bills u F a l H M σ) (hs : Screens u F floor) (m : ℕ) :
    ∃ D > (0:ℝ), ∃ R₀ ≥ (1:ℝ), ∀ R ≥ R₀, ∀ {f ω : Point 2 → ℝ} {y : Point 2},
      Check f ω H y → 9*R ≤ ‖y‖ → (∀ p, ‖p‖ ≤ 6*R → floor ≤ f p) →
      |compactPair A φ f ω 0 y| ≤ D/R^m := by
  obtain ⟨K,hK,B,hB,hk⟩ := hs m
  refine ⟨K * (M^5)^2,by positivity,B,hB,?_⟩
  intro R hR f ω y t hy hf
  have hr := hB.trans hR
  have hy' : 1 ≤ ‖y‖ := by linarith only [hy,hr]
  let z i := Lattice.siteAt (F i) y
  have hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  obtain ⟨d,hd,hu,he,_,_,_,ht⟩ := accounts h e ⟨one_pos,le_rfl⟩ hy' hz
  have hh := price_le hM hd one_pos he
  rw [one_pow,div_one] at hh
  refine le_of_tendsto (t.limit h A hz (norm_pos_iff.mp (zero_lt_one.trans_le hy'))).abs ?_
  filter_upwards [ht t,hk R hR 1 le_rfl,
    (tendsto_natCast_atTop_atTop.mono_left h.setup.large).eventually_ge_atTop (6*R),
    (tendsto_exp_atTop.comp h.setup.top).eventually_ge_atTop 2,
    hz.norm.eventually_const_le (show 8*R < ‖y‖ by linarith only [hy,hr])]
    with i hi hk' hn hi' hz'
  have hw := hk' hi.source (fun p hp => by
    rw [mul_one] at hp
    rw [in_window (hp.trans hn)]
    exact hf _ hp)
  refine (hi.bound (hw.separate hi.free hi.source hd (by linarith only [hu]) hi' hr hz')).trans ?_
  calc
    _ ≤ K/R^m * M^5 * M^5 := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
