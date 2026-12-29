module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Charge each pair of contacts at the actual depth of the trial track. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Crown

open Real Probe.Straight.Crown
open Probe.Straight.Leakage (labels seam extent_bounds)

open Filter Set MeasureTheory
open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Crown.Layout
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner.Polygon UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Window.Pulse

variable {g : UniqueCFT.Geometry.Crown.Layout} {n : ℕ} {N b e : ℝ} {S : Finset Sweep.Site → ℝ} {M C d L : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {A B D : Set ℂ}

private theorem arm (h : Tube.Box S U R) (ht : TranslationInvariant S) (r : ℝ) (hr : 0 < r) :
    contact S r (2*r) (2*r) ≤ excess S r (8*r) := by
  have h₂ : 0 ≤ 2*r := by positivity
  have h₆ : 0 ≤ 6*r := by positivity
  have h₈ : 0 ≤ 8*r := by positivity
  apply le_trans _ (contact_le_excess h.submod ht h.positive r h₈ h₂)
  rw [contact_eq_cost ht r h₂ h₂,contact_eq_cost ht r h₈ h₂]
  have he := cost_decreasing_increment h.submod ht r h₂ h₆ h₂
  rw [show 2*r + 6*r = 8*r by ring] at he
  linarith only [he]

private theorem local_average (hc : g.Track n N b e) (hg : g.Split A B D) (h : Tube.Box S U R)
    (ht : TranslationInvariant S) (hC : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d)
    (he : excess S g.d (8*g.d) ≤ L) (ha : Window A) (hb : Window B) (hd : Window D) :
    (∫ ω, cmi S (sites ω A) (sites ω B) (sites ω D) ∂Sweep.law) ≤
      14*charge n (S {0}) C d + 2*L := by
  have hi := g.sample_integrable S true
  have hj := g.sample_integrable S false
  let E := 14*charge n (S {0}) C d
  have hh : Integrable (fun _ => E) Sweep.law := integrable_const _
  have hf : Integrable (fun ω => E + g.sample S true ω) Sweep.law := hh.add hi
  have hu := integral_mono_ae (integrable_cmi S ha hb hd) (hf.add hj)
    (hw.mono fun _ hw' => sample_bound hc hg h (h.site ht) hC hw' ha hb hd)
  simp only [Pi.add_def] at hu
  rw [integral_add hf hj,integral_add hh hi,integral_const,probReal_univ,one_smul,
    g.sample_mean ht,g.sample_mean ht] at hu
  unfold E at hu
  linarith only [hu,(arm h ht g.d g.d_pos).trans he]

private theorem track_cost (hc : g.Track n N b e) (h : Tube.Box S U R)
    (ht : TranslationInvariant S) (hC : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d)
    (hL : 0 ≤ L) (he : excess S g.d (8*g.d) ≤ L) :
    (∫ r in Icc b e, seamCost S r (g.span r) (UniqueCFT.Geometry.Polygon.rounded n (g.span r) r) (UniqueCFT.Geometry.Crown.cut n) / r) ≤
      8*rate (S {0}) C d L*(n:ℝ)^4 := by
  have hu := local_average hc hc.split h ht hC hw he (g.window_upperPart b) (g.window_stadium b)
    (g.window_outerPart b)
  have hz : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by linarith only [cast_large hc.large])
  have ha : 14*charge n (S {0}) C d + 2*L ≤ rate (S {0}) C d L * (n:ℝ)^2 := by
    unfold charge count Probe.Straight.Crown.rate
    linarith only [mul_le_mul_of_nonneg_left hz hL]
  refine (hc.seam_integral (h.entropy ht)).2.trans ?_
  exact (mul_le_mul_of_nonneg_left (hu.trans ha)
    (by positivity : 0 ≤ 8*(n:ℝ)^2)).trans_eq (by ring)

theorem local_seam {w : ℝ} (h : Tube.Box S U R) (ht : TranslationInvariant S) (hC : 0 ≤ C)
    (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d) (hL : 0 ≤ L) (he : excess S (depth n N) (8*depth n N) ≤ L)
    (hn : 256 ≤ n) (hv : w ∈ Ioc (0:ℝ) 1) (hnw : 1000 ≤ (n:ℝ)*w) (hN : 0 < N) :
    (∫ r in Icc N (2*N), mean S n w r / r) ≤ 2*(8*rate (S {0}) C d L*(n:ℝ)^4) := by
  have hp := rate_nonneg hC hL (S {0}) d
  have hK := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) hp) (pow_nonneg (Nat.cast_nonneg n) 4)
  refine exchange (h.entropy ht) hn hv hnw hN hK ?_
  intro X hX
  have hl : 2*N*sin (angle n) ≤ X := hX.1
  have hu : X ≤ 2*N := hX.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hv.2] : 2*w ≤ 2) hN.le)
  have hi : N*sin (angle n) ≤ X :=
    (mul_le_mul_of_nonneg_right (show N ≤ 2*N by linarith only [hN])
      (sine_bounds hn).1).trans hl
  have hj := UniqueCFT.Geometry.Crown.Layout.trial_track hn hN hi hu le_rfl (le_mul_of_one_le_left hN.le one_le_two) le_rfl hl
  have hh := track_cost hj h ht hC hw hL he
  simp only [UniqueCFT.Geometry.Crown.Layout.span,trialLayout] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Crown
end
