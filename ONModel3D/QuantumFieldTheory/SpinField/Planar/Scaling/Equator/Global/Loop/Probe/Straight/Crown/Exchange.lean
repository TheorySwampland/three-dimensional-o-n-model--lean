module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Reading

/-! Integrate the fixed tracks across the label strip. The same arm length
occurs in its width and in the lower bound on the label speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open Filter Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Polygon
open Leakage (labels seam extent_bounds)

variable {S : Finset Sweep.Site → ℝ} {M w N r X x : ℝ} {n : ℕ}
open Window.Pulse

theorem joint_integrable (hs : StripEntropy S M) (hn : 256 ≤ n) (hN : 0 < N) (w : ℝ) :
    Integrable (fun p : ℝ × ℝ => raw S n p.1 p.2 / p.1)
      ((volume.restrict (Icc N (2*N))).prod (volume.restrict (strip n w N))) := by
  unfold strip
  refine Integrable.of_bound ((measurable_raw S hn).div measurable_fst).aestronglyMeasurable
    (area M n * (2*N)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
    with z hz
  have hp := hN.trans_le hz.1
  rw [norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
  have hh := raw_bound hs n z.1 z.2
  have ha : 0 ≤ area M n := by
    have hm := (abs_nonneg _).trans (hs.site 0 ∅)
    exact mul_nonneg (mul_nonneg zero_le_two hm) measureReal_nonneg
  rw [pow_two,← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz.2 ha) hp.le)

theorem exchange (hs : StripEntropy S M) (hn : 256 ≤ n) (hw : w ∈ Ioc (0:ℝ) 1)
    (hnw : 1000 ≤ (n:ℝ)*w) (hN : 0 < N) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ X ∈ strip n w N, (∫ r in Icc N (2*N), raw S n r X / r) ≤ K) :
    (∫ r in Icc N (2*N), mean S n w r / r) ≤ 2*K := by
  have hi := joint_integrable hs hn hN w
  have hx := integral_mono_of_nonneg
    ((ae_restrict_mem measurableSet_Icc).mono fun r hr =>
      mul_nonneg (mul_pos hw.1 hN).le (div_nonneg
        (mean_nonneg hs hn hw.1 hnw (hN.trans_le hr.1)) (hN.trans_le hr.1).le))
    hi.integral_prod_left
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hr => coordinate hs hn hw hnw hN hr)
  rw [integral_const_mul,integral_integral_swap (f := fun r X => raw S n r X / r) hi] at hx
  have he : MeasurableSet (strip n w N) := measurableSet_Icc
  have hc : IntegrableOn (fun _ => K) (strip n w N) := by unfold strip; exact integrable_const _
  have hu := integral_mono_ae hi.integral_prod_right hc ((ae_restrict_mem he).mono h)
  rw [setIntegral_const,smul_eq_mul,strip,Real.volume_real_Icc] at hu
  have hm := hw.1
  have hl : max (2*w*N-2*N*sin (angle n)) 0 ≤ 2*w*N :=
    max_le (sub_le_self _ (mul_nonneg (by positivity) (sine_bounds hn).1)) (by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos hm hN)
  exact (hx.trans (hu.trans (mul_le_mul_of_nonneg_right hl hK))).trans_eq (by ring)

variable {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C d L : ℝ}

theorem local_seam (h : Tube.Box S U R) (ht : TranslationInvariant S) (hC : 0 ≤ C)
    (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d) (hL : 0 ≤ L) (he : ∀ r > 0, excess S r (8*r) ≤ L)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
