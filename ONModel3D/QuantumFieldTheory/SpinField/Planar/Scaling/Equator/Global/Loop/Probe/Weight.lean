module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Crown
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! For a fixed angular subinterval, the weighted deficit is
nonnegative and increases with the length of the base tube. Integrals
in the length variable therefore exist on the entire quarter-turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {S : Finset Sweep.Site → ℝ} {d r M a b u v : ℝ}

def density (S : Finset Sweep.Site → ℝ) (d r u φ : ℝ) :=
  sin φ * (rootMean S r - angular S d r u φ)

def band (S : Finset Sweep.Site → ℝ) (d r a b u : ℝ) :=
  ∫ φ in a..b, density S d r u φ

theorem angular_integrable (hm : SiteBound S M) (d r u a b : ℝ) :
    IntervalIntegrable (angular S d r u) volume a b := by
  have hp : Measurable (fun φ : ℝ => (u,φ)) := measurable_const.prodMk measurable_id
  have ha : Measurable (angular S d r u) := by
    simpa only [Function.comp_def,Function.uncurry] using (measurable_angular S d r).comp hp
  have hi (x y : ℝ) : IntegrableOn (angular S d r u) (Ioc x y) :=
    Integrable.of_bound ha.aestronglyMeasurable M (.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact angular_bound hm ..)
  exact ⟨hi a b,hi b a⟩

theorem density_integrable (hm : SiteBound S M) (d r u a b : ℝ) :
    IntervalIntegrable (density S d r u) volume a b :=
  (intervalIntegrable_const.sub (angular_integrable hm d r u a b)).continuousOn_mul
    continuous_sin.continuousOn

theorem density_nonneg (h : Gap d r) (hs : StripEntropy S M)
    (hu : u ∈ Icc 0 (π/2)) {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    0 ≤ density S d r u φ :=
  mul_nonneg (sin_nonneg_of_mem_Icc hφ) (h.deficit hs.submod hs.site hu hφ).1

theorem band_nonneg (h : Gap d r) (hs : StripEntropy S M)
    (ha : 0 ≤ a) (hb : b ≤ π) (hab : a ≤ b) (hu : u ∈ Icc 0 (π/2)) :
    0 ≤ band S d r a b u :=
  intervalIntegral.integral_nonneg hab fun _ hx =>
    density_nonneg h hs hu (Icc_subset_Icc ha hb hx)

theorem band_mono (h : Gap d r) (hs : StripEntropy S M)
    (ha : 0 ≤ a) (hb : b ≤ π) (hab : a ≤ b) :
    MonotoneOn (band S d r a b) (Icc 0 (π/2)) := by
  intro u hu v hv huv
  apply intervalIntegral.integral_mono_on hab (density_integrable hs.site ..)
    (density_integrable hs.site ..)
  intro φ hφ
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (angular_anti h hs.submod hs.site hu hv huv φ) _)
    (sin_nonneg_of_mem_Icc (Icc_subset_Icc ha hb hφ))

theorem band_integrable (h : Gap d r) (hs : StripEntropy S M)
    (ha : 0 ≤ a) (hb : b ≤ π) (hab : a ≤ b)
    (hu : 0 ≤ u) (hv : v ≤ π/2) (huv : u ≤ v) :
    IntervalIntegrable (band S d r a b) volume u v := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le huv]
  exact (band_mono h hs ha hb hab).mono (Icc_subset_Icc hu hv)

theorem full (h : Gap d r) (hs : StripEntropy S M) (u : ℝ) :
    d*r * band S d r 0 π u = 2*d*r*rootMean S r - slice S d r u := by
  unfold band density
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub ((continuous_sin.intervalIntegrable _ _).mul_const _)
      ((angular_integrable hs.site ..).continuousOn_mul continuous_sin.continuousOn),
    intervalIntegral.integral_mul_const,integral_sin,cos_zero,cos_pi,h.slice_angular]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
