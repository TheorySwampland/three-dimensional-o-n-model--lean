module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Flow

/-! Integrating the radial variation after subtraction of the common disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M w r t x D : ℝ}


variable {L q : ℝ}

def relative (S : Finset Sweep.Site → ℝ) (n : ℕ) (q s : ℝ) :=
  polygonCost S n q (exp s) - diskLog S s

theorem variation (hs : StripEntropy S M) (hn : 2 ≤ n) (hL : 0 < L) (t : ℝ) :
    let q := exp (t+L)
    IntegrableOn (fun z => flow S n q (t+z)) (Ioo 0 L) ∧
    (∫ z in Ioo 0 L, flow S n q (t+z)) = -relative S n q t := by
  intro q
  have ht : t ≤ t+L := le_add_of_nonneg_right hL.le
  have hq : log q = t+L := log_exp _
  have hF := radial_ac hs.site hn (exp_pos _) (ht.trans_eq hq.symm)
  rw [hq] at hF
  have hR : AbsolutelyContinuousOnInterval (relative S n q) t (t+L) :=
    hF.fun_sub (hs.disk_regular t (t+L))
  have hd : ∀ᵐ s ∂volume.restrict (Ioo t (t+L)),
      deriv (relative S n q) s = flow S n q s := by
    have hh := hF.ae_differentiableAt
    rw [uIcc_of_le ht] at hh
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hh] with s hs' hf
    have hg : DifferentiableAt ℝ (diskLog S) s :=
      ((hs.diskRemainder_deriv (exp_pos s)).comp s (hasDerivAt_exp s)).differentiableAt
    unfold relative
    rw [deriv_fun_sub (hf (Ioo_subset_Icc_self hs')) hg,radial_signed_variation hs hn
      (exp_lt_exp.mpr hs'.2) (hf (Ioo_subset_Icc_self hs')),hs.disk_derivative,flow]
    ring
  have hi : IntervalIntegrable (flow S n q) volume t (t+L) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
      hR.intervalIntegrable_deriv).congr hd
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mp ?_,?_⟩
  · simpa only [sub_self,add_sub_cancel_left] using hi.comp_add_left t
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_comp_add_left (flow S n q),add_zero,
    intervalIntegral.integral_of_le ht,integral_Ioc_eq_integral_Ioo,← integral_congr_ae hd,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht,hR.integral_deriv_eq_sub]
  have he : relative S n q (t+L) = 0 := by
    rw [relative,cost_disk _ (by omega : 0 < n),diskLog,diskRemainder]
    ring
  rw [he,zero_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
