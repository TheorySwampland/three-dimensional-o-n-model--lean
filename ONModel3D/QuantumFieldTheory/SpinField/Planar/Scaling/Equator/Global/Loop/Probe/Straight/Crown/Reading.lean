module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Join
public import UniqueCFT.Entropy.Inner.Crown.Sweep

/-! Average the two disk readings on the common set of good frames.
An eight-radius arm pays for the two-radius contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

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

theorem frame_average (hc : g.Track n N b e) (hg : g.Split A B D) (h : Tube.Box S U R)
    (ht : TranslationInvariant S) (hC : 0 ≤ C) (hw : ∀ᵐ ω ∂law, Tube.Box.Bound U R ω C d)
    (he : ∀ r > 0, excess S r (8*r) ≤ L) (ha : Window A) (hb : Window B) (hd : Window D) :
    (∫ ω, cmi S (sites ω A) (sites ω B) (sites ω D) ∂law) ≤
      14*charge n (S {0}) C d + 2*L := by
  have hi := g.sample_integrable S true
  have hj := g.sample_integrable S false
  let E := 14*charge n (S {0}) C d
  have hh : Integrable (fun _ => E) law := integrable_const _
  have hf : Integrable (fun ω => E + g.sample S true ω) law := hh.add hi
  have hu := integral_mono_ae (integrable_cmi S ha hb hd) (hf.add hj)
    (hw.mono fun _ hw' => sample_bound hc hg h (h.site ht) hC hw' ha hb hd)
  simp only [Pi.add_def] at hu
  rw [integral_add hf hj,integral_add hh hi,integral_const,probReal_univ,one_smul,
    g.sample_mean ht,g.sample_mean ht] at hu
  unfold E at hu
  linarith only [hu,(arm h ht g.d g.d_pos).trans (he g.d g.d_pos)]

def rate (M C d L : ℝ) := 14 * (2 * (1600 * (1+10^7)^2) * (3*price M C d)) + 2*L

theorem rate_nonneg (hC : 0 ≤ C) (hL : 0 ≤ L) (M d : ℝ) : 0 ≤ rate M C d L := by
  unfold rate
  have hp := price_nonneg hC M d
  positivity

theorem track_cost (hc : g.Track n N b e) (h : Tube.Box S U R)
    (ht : TranslationInvariant S) (hC : 0 ≤ C) (hw : ∀ᵐ ω ∂law, Tube.Box.Bound U R ω C d)
    (hL : 0 ≤ L) (he : ∀ r > 0, excess S r (8*r) ≤ L) :
    (∫ r in Icc b e, seamCost S r (g.span r) (UniqueCFT.Geometry.Polygon.rounded n (g.span r) r) (UniqueCFT.Geometry.Crown.cut n) / r) ≤
      8*rate (S {0}) C d L*(n:ℝ)^4 := by
  have hu := frame_average hc hc.split h ht hC hw he (g.window_upperPart b) (g.window_stadium b)
    (g.window_outerPart b)
  have hz : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by linarith only [cast_large hc.large])
  have ha : 14*charge n (S {0}) C d + 2*L ≤ rate (S {0}) C d L * (n:ℝ)^2 := by
    unfold charge count rate
    linarith only [mul_le_mul_of_nonneg_left hz hL]
  refine (hc.seam_integral (h.entropy ht)).2.trans ?_
  exact (mul_le_mul_of_nonneg_left (hu.trans ha)
    (by positivity : 0 ≤ 8*(n:ℝ)^2)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
