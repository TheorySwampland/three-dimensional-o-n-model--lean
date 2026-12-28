module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Order.Slice

/-! Extract a fixed angular interval from the area integral. The
endpoint of the interval may move with the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip.Panel

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Anchor
open Front (point face domain continuous_point)
open UniqueCFT.Geometry (Observed)

variable (p : Panel) {S : Finset Sweep.Site → ℝ} {M b r γ : ℝ}

theorem subarc (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hb : 0 < b) (hg : 2*b ≤ γ) (hg' : γ ≤ π) {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo 0 b))
    (h : ∀ θ ∈ Ioo 0 b, q θ ≤ p.majorant S (point r (γ-θ))) :
    (1-cos b) * (∫ θ in Ioo 0 b, q θ) ≤ p.slice S r := by
  have hi : IntegrableOn (p.edge S r) (Ioo 0 π) :=
    (p.edge_observed hs.site measurable_const measurable_id _).integrable
  have hj : IntegrableOn (fun θ => p.edge S r (γ-θ)) (Ioo 0 b) :=
    (p.edge_observed hs.site measurable_const (measurable_const.sub measurable_id) _).integrable
  have ha : Ioo (γ-b) γ ⊆ Ioo 0 π :=
    Ioo_subset_Ioo (by linarith only [hg,hb]) hg'
  have hm := setIntegral_mono_set hi (.of_forall (p.edge_nonneg hs he r)) ha.eventuallySubset
  refine le_trans ?_ hm
  have hx := intervalIntegral.integral_comp_sub_left (a := 0) (b := b) (p.edge S r) γ
  rw [intervalIntegral.integral_of_le hb.le,sub_zero,
    intervalIntegral.integral_of_le (sub_le_self γ hb.le),integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at hx
  rw [← hx,← integral_const_mul]
  refine setIntegral_mono_on (hq.const_mul _) hj measurableSet_Ioo ?_
  intro θ hθ
  have hv : γ-θ ∈ Icc 0 π :=
    ⟨by linarith only [hg,hθ.2,hb],by linarith only [hg',hθ.1]⟩
  have hc := strictAntiOn_cos.antitoneOn (show b ∈ Icc 0 π from
    ⟨hb.le,by linarith only [hg,hg',hb]⟩) hv (by linarith only [hg,hθ.2])
  exact (mul_le_mul_of_nonneg_left (h θ hθ) (sub_nonneg.mpr (cos_le_one b))).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hc _) (p.nonneg hs he _))

theorem slice_integrable (hm : SiteBound S M) {l : ℝ} (hl : 0 < l) (u : ℝ) :
    IntegrableOn (fun r => r * p.slice S r) (Ioo l u) := by
  have hr : Observed (volume.restrict (Ioo l u)) id := by
    refine ⟨measurable_id,u,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (abs_of_pos (hl.trans hx.1)).trans_le hx.2.le
  exact (hr.mul (p.slice_observed hm measurable_id _)).integrable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip.Panel
end
