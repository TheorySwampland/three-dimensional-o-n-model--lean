module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Order.Panel

/-! A radial sweep of the first cap pays for any subarc with a
positive lower bound on the normal speed. The cap center stays one
radius below a fixed anchor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip.Panel

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Anchor
open Front (point face domain continuous_point)
open UniqueCFT.Geometry (Observed)

variable (p : Panel) {S : Finset Sweep.Site → ℝ} {M a b r : ℝ}

def edge (S : Finset Sweep.Site → ℝ) (r φ : ℝ) :=
  (1-cos φ) * p.majorant S (point r φ)

def slice (S : Finset Sweep.Site → ℝ) (r : ℝ) :=
  ∫ φ in Ioo 0 π, p.edge S r φ

theorem edge_nonneg (hs : StripEntropy S M) (he : ExteriorMonotone S) (r φ : ℝ) :
    0 ≤ p.edge S r φ :=
  mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (p.nonneg hs he _)

theorem slice_nonneg (hs : StripEntropy S M) (he : ExteriorMonotone S) (r : ℝ) :
    0 ≤ p.slice S r := integral_nonneg (p.edge_nonneg hs he r)

theorem edge_observed (hm : SiteBound S M) {Ω : Type*} [MeasurableSpace Ω]
    {r u : Ω → ℝ} (hr : Measurable r) (hu : Measurable u) (μ : Measure Ω) :
    Observed μ (fun x => p.edge S (r x) (u x)) := by
  have hg : Measurable (fun x => p.majorant S (point (r x) (u x))) :=
    (p.measurable S).comp (continuous_point.measurable.comp (hr.prodMk hu))
  refine ⟨(measurable_const.sub (measurable_cos.comp hu)).mul hg,2*(M+M),?_⟩
  filter_upwards with x
  rw [edge,abs_mul]
  exact mul_le_mul ((abs_sub _ _).trans (by rw [abs_one]; linarith only [abs_cos_le_one (u x)]))
    (p.bound hm _) (abs_nonneg _) zero_le_two

theorem slice_observed (hm : SiteBound S M) {Ω : Type*} [MeasurableSpace Ω]
    {r : Ω → ℝ} (hr : Measurable r) (μ : Measure Ω) :
    Observed μ (fun x => p.slice S (r x)) := by
  have h : Observed μ (fun x => ∫ φ in (0:ℝ)..π, p.edge S (r x) φ) :=
    observed_interval (g := fun x => p.edge S (r x)) pi_pos.le
      (p.edge_observed hm (hr.comp measurable_fst) measurable_snd _)
  simpa only [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo,slice] using h

theorem area (hs : StripEntropy S M) (he : ExteriorMonotone S) (ha : 0 < a) (b : ℝ) :
    (∫ r in Ioo a b, r * p.slice S r) ≤ p.price S := by
  let μ := (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo 0 π))
  have hx : Observed μ Prod.fst := by
    refine ⟨measurable_fst,b,?_⟩
    have hv : ∀ᵐ z ∂μ, z.1 ∈ Ioo a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hv] with z hz
    exact (abs_of_pos (ha.trans hz.1)).trans_le hz.2.le
  have hi : IntegrableOn (fun q : ℝ × ℝ => q.1 * p.edge S q.1 q.2)
      (Ioo a b ×ˢ Ioo 0 π) (volume.prod volume) := by
    rw [IntegrableOn,← Measure.prod_restrict]
    exact (hx.mul (p.edge_observed hs.site measurable_fst measurable_snd μ)).integrable
  have hu : (∫ z in face a b, p.majorant S z) ≤ p.price S :=
    (setIntegral_le_integral (p.integrable hs) (.of_forall (p.nonneg hs he))).trans_eq (p.total hs)
  rw [Front.area ha,domain,Measure.volume_eq_prod] at hu
  simp only [mul_assoc] at hu
  refine le_trans (le_of_eq ?_) hu
  change _ = ∫ q in Ioo a b ×ˢ Ioo 0 π, q.1 * p.edge S q.1 q.2 ∂volume.prod volume
  rw [setIntegral_prod _ hi]
  simp only [slice,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip.Panel
end
