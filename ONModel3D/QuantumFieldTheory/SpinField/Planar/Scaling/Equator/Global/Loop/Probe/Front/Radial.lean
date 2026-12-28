module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Bound

/-! The exact radial sweep inequality in angular coordinates.
For every fixed test, all widths on a finite interval are paid by
one charge at the two extreme radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.Inner
open Arm.Slot (charge)
open UniqueCFT.Geometry (Observed)

variable {L s t M : ℝ} {P : Set ℂ} {S : Finset Sweep.Site → ℝ}

def edge (S : Finset Sweep.Site → ℝ) (P : Set ℂ) (L r φ : ℝ) :=
  (1-cos φ) * gain S P L (point r φ)

def bill (S : Finset Sweep.Site → ℝ) (P : Set ℂ) (L r : ℝ) :=
  ∫ φ in Ioo 0 π, edge S P L r φ

theorem edge_observed (hb : SiteBound S M) (hp : Sweep.Window P) (L : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {r u : Ω → ℝ}
    (hr : Measurable r) (hu : Measurable u) (μ : Measure Ω) :
    Observed μ (fun x => edge S P L (r x) (u x)) := by
  have hg : Measurable (fun x => gain S P L (point (r x) (u x))) :=
    (gain_measurable S hp L).comp (continuous_point.measurable.comp (hr.prodMk hu))
  refine ⟨(measurable_const.sub (measurable_cos.comp hu)).mul hg,2*(2*M),?_⟩
  filter_upwards with x
  rw [edge,abs_mul]
  exact mul_le_mul ((abs_sub _ _).trans (by rw [abs_one]; linarith only [abs_cos_le_one (u x)]))
    (gain_bound hb ..) (abs_nonneg _) zero_le_two

theorem bill_observed (hb : SiteBound S M) (hp : Sweep.Window P) (L : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {r : Ω → ℝ}
    (hr : Measurable r) (μ : Measure Ω) : Observed μ (fun x => bill S P L (r x)) := by
  have h : Observed μ (fun x => ∫ φ in (0:ℝ)..π, edge S P L (r x) φ) :=
    observed_interval (g := fun x => edge S P L (r x)) pi_pos.le
      (edge_observed hb hp L (hr.comp measurable_fst) measurable_snd _)
  simpa only [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo,bill] using h

theorem bill_nonneg (hs : Submodular S) (hp : Sweep.Window P)
    (hu : ∀ z ∈ P, 0 ≤ z.im) {r : ℝ} (hr : 0 < r) (L : ℝ) : 0 ≤ bill S P L r := by
  apply setIntegral_nonneg measurableSet_Ioo
  intro φ hφ
  exact mul_nonneg (sub_nonneg.mpr (cos_le_one _))
    (gain_nonneg hs hp L fun h => (point_im hr hφ).not_ge (hu _ h))

theorem radial (hs : StripEntropy S M) (hL : 0 ≤ L) (ha : 0 < s) (hp : Sweep.Window P)
    (hd : Disjoint (tube' t L) P) :
    (∫ r in Ioo s t, r * bill S P L r) ≤ charge S P (tube' s L) (tube' t L \ tube' s L) := by
  have hh := integrated hs hL ha hp hd
  let μ := (volume.restrict (Ioo s t)).prod (volume.restrict (Ioo 0 π))
  have hx : Observed μ Prod.fst := by
    refine ⟨measurable_fst,t,?_⟩
    have hv : ∀ᵐ z ∂μ, z.1 ∈ Ioo s t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hv] with z hz
    exact (abs_of_pos (ha.trans hz.1)).trans_le hz.2.le
  have ho := hx.mul (edge_observed hs.site hp L measurable_fst measurable_snd μ)
  have hi : IntegrableOn (fun q : ℝ × ℝ =>
      q.1 * edge S P L q.1 q.2) (Ioo s t ×ˢ Ioo 0 π) (volume.prod volume) := by
    rw [IntegrableOn,← Measure.prod_restrict]
    exact ho.integrable
  rw [area ha,domain,Measure.volume_eq_prod] at hh
  simp only [mul_assoc] at hh
  refine le_trans (le_of_eq ?_) hh
  change _ = ∫ q in Ioo s t ×ˢ Ioo 0 π, q.1 * edge S P L q.1 q.2 ∂volume.prod volume
  rw [setIntegral_prod _ hi]
  simp only [bill,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end
