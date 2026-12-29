module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Arc.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Arc.Integral
import Mathlib.Tactic.Linarith

/-! Average the common-cap comparison over labels, then over any translated band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Front (mask mask_valid)

open UniqueCFT.Geometry.Crown (cut)

variable {S : Finset Sweep.Site → ℝ} {M : ℝ} {n : ℕ} {w v b : ℝ}

theorem label_split (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hn : 2 ≤ n) (hw : w ∈ Ioc (0:ℝ) 1) (hnw : 1000 ≤ (n:ℝ)*w)
    (hv : w ≤ v) (hb : 0 < b) (hcut : b ≤ cut n) (t : ℝ) :
    loss S (b/2) v t ≤ w/v * loss S (b/2) w t +
      96 * ((∫ x in labels, edge S n w t x) + b * (∫ x in labels, seam S n w t x)) := by
  have hn' : 0 < n := by omega
  have hi := integrable_edge_label hs hn' w t
  have hj := (integrable_seam_label hs hn' w t).const_mul b
  let R := profileRemainder S (exp t) (tip (b/2)) w
  have hc : IntegrableOn (fun _ => R) labels := integrableOn_const measure_Icc_lt_top.ne
  have hu : (∫ _ in labels, R) ≤ ∫ x in labels, 2 * (edge S n w t x + b * seam S n w t x) := by
    refine setIntegral_mono_on hc ((hi.add hj).const_mul 2) measurableSet_Icc ?_
    intro x hx
    rw [mul_add,← mul_assoc]
    exact profile_inequality hs hn hw.1 hnw hb hcut hx t
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_add hi hj,integral_const_mul,
    labels,volume_real_Icc] at hu
  norm_num at hu
  have he := loss_split hs hf hw.1 hv (b/2) t
  unfold R at hu
  unfold labels
  linarith only [hu,he]

theorem arc_split (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hn : 2 ≤ n) (hw : w ∈ Ioc (0:ℝ) 1) (hnw : 1000 ≤ (n:ℝ)*w)
    (hv : w ≤ v) (hb : 0 < b) (hcut : b ≤ cut n) (k : ℕ) (t : ℝ) :
    (∫ s in Potential.band k, loss S (b/2) v (t+s)) ≤
      w/v * (∫ s in Potential.band k, loss S (b/2) w (t+s)) +
        96 * ((∫ s in Potential.band k, ∫ x in labels, edge S n w (t+s) x) +
          b * (∫ s in Potential.band k, ∫ x in labels, seam S n w (t+s) x)) := by
  have hn' : 0 < n := by omega
  have hi := integrable_edge hs hn' w t k
  have hj := (integrable_seam hs hn' w t k).const_mul b
  have hl := (loss_integrable hs (half_pos hb).le hw.1 t k).const_mul (w/v)
  have hr := (hi.add hj).const_mul 96
  rw [← integral_const_mul, ← integral_const_mul b, ← integral_add' hi hj,
    ← integral_const_mul, ← integral_add' hl hr]
  exact setIntegral_mono_on (loss_integrable hs (half_pos hb).le (hw.1.trans_le hv) t k)
    (hl.add hr) measurableSet_Icc (fun _ _ => label_split hs hf hn hw hnw hv hb hcut _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
