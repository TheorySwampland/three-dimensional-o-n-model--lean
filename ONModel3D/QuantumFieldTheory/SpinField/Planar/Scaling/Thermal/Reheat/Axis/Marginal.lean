module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Growth

/-! The energy marginal of a radial decaying spectrum has a monotone
density, given by the mass of the shells below each energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Filter MeasureTheory NonGaussian QFTInfra.Foundation Set
open Critical.Rotation (EnergyPoint)
open Harmonic.Pair (axisPoint)
open Harmonic.Spectrum (Law Radial mixing)
open Equator.Rigid (laplace laplace_ext laplace_shell shell shell_damp shell_energy)
open Equator.Rigid.Special.Axis (density mass_below)
open scoped ENNReal Topology

theorem marginal {P : Point 2 → ℝ} {σ : Measure EnergyPoint}
    (h : Law P σ) (hr : Radial P) (hd : Tendsto (fun t => P (axisPoint t)) atTop (𝓝 0)) :
    ∃ d : ℝ → ℝ, Monotone d ∧ σ.map Prod.fst = Equator.Law.Trace.energy d := by
  let m := mixing σ
  have hm := h.mixture hr hd
  have : IsLocallyFiniteMeasure m := hm.locallyFinite
  have hnonneg : ∀ᵐ x ∂σ.map Prod.fst, 0 ≤ x := by
    have hs : MeasurableSet {x : ℝ | 0 ≤ x} := measurableSet_Ici
    exact (ae_map_iff measurable_fst.aemeasurable hs).mpr (Harmonic.Spectrum.energy h.cone)
  have hi {r : ℝ} (hr : 0 < r) :
      Integrable (fun x => Real.exp (-(r*x))) (σ.map Prod.fst) :=
    (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mpr (h.integrable hr)
  have he : σ.map Prod.fst = shell m := by
    refine laplace_ext hnonneg ((shell_energy hm.nonneg).mono fun _ hx => hx.le)
      (hi one_pos) (shell_damp one_pos (hm.integrable _ one_pos)) ?_
    intro r hpos
    rw [laplace_shell hpos]
    calc
      laplace (σ.map Prod.fst) r = P (axisPoint r) := by
        unfold laplace
        rw [integral_map (f := fun x => Real.exp (-(r*x))) measurable_fst.aemeasurable
          (by fun_prop)]
        exact h.laplace hpos
      _ = laplace m r / r := hm.axis r hpos
  have hz (x : ℝ) (hx : x ≤ 0) : m (Iio x) = 0 :=
    measure_mono_null (fun _ hy => not_le.mpr ((mem_Iio.mp hy).trans_le hx))
      (ae_iff.mp hm.nonneg)
  have hfinite (x : ℝ) : m (Iio x) ≠ ∞ := by
    by_cases hx : 0 < x
    · exact (lt_of_le_of_lt (mass_below hx (hm.integrable _ (inv_pos.mpr hx)))
        ENNReal.ofReal_lt_top).ne
    · rw [hz x (le_of_not_gt hx)]
      exact ENNReal.zero_ne_top
  let d (x : ℝ) := (m (Iio x)).toReal
  refine ⟨d, fun x y hxy => ENNReal.toReal_mono (hfinite y) (measure_mono (Iio_subset_Iio hxy)), ?_⟩
  rw [he, density m, Equator.Law.Trace.energy]
  congr 1
  funext x
  by_cases hx : x ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hx]
    exact (ENNReal.ofReal_toReal (hfinite x)).symm
  · rw [indicator_of_notMem hx, hz x (le_of_not_gt hx), ENNReal.ofReal_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
